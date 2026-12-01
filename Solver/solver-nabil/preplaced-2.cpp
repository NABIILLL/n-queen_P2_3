#include <cmath>
#include <cstdint>
#include <utility>
#include <vector>

#include "nqueens.h"  // Diwajibkan oleh Aturan 3

namespace {

// Membungkus seluruh state ke dalam Struct untuk menghindari Variabel Global (Aturan 2)
struct ExtremePreplacedSolver {
  int n;
  int board[32] = {};
  int row_fixed[32] = {};
  std::uint64_t allowed_mask[32] = {};
  std::vector<std::vector<int>> results;

  // Constructor untuk inisialisasi awal
  explicit ExtremePreplacedSolver(int size) : n(size) {
    const std::uint64_t full_mask = (1ULL << n) - 1ULL;
    for (int i = 0; i < n; ++i) {
      row_fixed[i] = -1;
      allowed_mask[i] = full_mask;  // Awalnya seluruh papan aman
    }
    // Memesan ruang untuk mencegah alokasi heap berulang
    results.reserve(50000);
  }

  void dfs(int row, std::uint64_t dyn_cols, std::uint64_t dyn_ld,
           std::uint64_t dyn_rd) {
    if (row == n) {
      // Merakit solusi murni saat runtime (Aturan 4)
      results.emplace_back(board, board + n);
      return;
    }

    // Jika baris ini sudah terkunci oleh ratu preplaced
    if (row_fixed[row] != -1) {
      // Cek apakah posisi ratu preplaced ini diancam oleh ratu baru dari baris atas
      const std::uint64_t dyn_threats = dyn_cols | dyn_ld | dyn_rd;
      if ((dyn_threats & (1ULL << board[row])) != 0ULL) {
        return;  // Ratu preplaced terancam, cabang mati
      }

      // Lewati penempatan, cukup geser ancaman dinamis ratu-ratu baru ke bawah
      dfs(row + 1, dyn_cols, dyn_ld >> 1, dyn_rd << 1);
      return;
    }

    // Trik De Morgan: Tumpuk allowed_mask (bebas ancaman statis) dengan ancaman dinamis
    std::uint64_t avail = allowed_mask[row] & ~(dyn_cols | dyn_ld | dyn_rd);

    while (avail != 0ULL) {
      const std::uint64_t p = avail & (~avail + 1ULL);
      avail ^= p;

      board[row] = __builtin_ctzll(p);  // Eksekusi tingkat register

      // Lanjut ke baris berikutnya, hanya membawa ancaman dari ratu-ratu baru
      dfs(row + 1, dyn_cols | p, (dyn_ld | p) >> 1, (dyn_rd | p) << 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n <= 0 || n > 32) return {};

  // Inisiasi struct di dalam ruang lingkup lokal (mematuhi larangan global variable)
  ExtremePreplacedSolver solver(n);

  // 1. Validasi Early Rejection: Pastikan ratu preplaced tidak saling menyerang
  for (size_t i = 0; i < preplaced.size(); ++i) {
    const int r1 = preplaced[i].first;
    const int c1 = preplaced[i].second;
    for (size_t j = i + 1; j < preplaced.size(); ++j) {
      const int r2 = preplaced[j].first;
      const int c2 = preplaced[j].second;
      // Cek kesamaan baris, kolom, atau diagonal
      if (r1 == r2 || c1 == c2 || std::abs(r1 - r2) == std::abs(c1 - c2)) {
        return solver.results;  // Konflik, mustahil ada solusi
      }
    }
  }

  const std::uint64_t full_mask = (1ULL << n) - 1ULL;
  std::uint64_t static_threats[32] = {};

  // 2. Petakan semua ancaman statis (vertikal & diagonal) dari ratu preplaced
  for (const auto& pq : preplaced) {
    const int pr = pq.first;
    const int pc = pq.second;
    solver.row_fixed[pr] = pc;
    solver.board[pr] = pc;  // Langsung catat posisinya di papan

    for (int r = 0; r < n; ++r) {
      static_threats[r] |= (1ULL << pc);  // Ancaman vertikal

      const int d1 = pc + (r - pr);
      if (d1 >= 0 && d1 < n) static_threats[r] |= (1ULL << d1);  // Diagonal kanan (\)

      const int d2 = pc - (r - pr);
      if (d2 >= 0 && d2 < n) static_threats[r] |= (1ULL << d2);  // Diagonal kiri (/)
    }
  }

  // 3. Konversi ke allowed_mask agar DFS berjalan sangat ringan
  for (int r = 0; r < n; ++r) {
    solver.allowed_mask[r] = full_mask & ~static_threats[r];
  }

  // 4. Mulai pencarian murni di runtime
  solver.dfs(0, 0ULL, 0ULL, 0ULL);

  return solver.results;
}
