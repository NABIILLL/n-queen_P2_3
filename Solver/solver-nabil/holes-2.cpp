#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

// Membungkus semuanya dalam struct agar tidak ada variabel global,
// sesuai aturan pengecualian pada dokumen proyek.
struct ExtremeHoledSolver {
  int n;
  int board[32] = {};
  std::uint64_t allowed_mask[32] = {};  // Menyimpan bit petak yang BUKAN lubang per baris
  std::vector<std::vector<int>> results;

  ExtremeHoledSolver(int size, const std::vector<std::string>& grid) : n(size) {
    const std::uint64_t full_mask = (1ULL << n) - 1ULL;

    // Pre-kalkulasi petak legal (Hukum De Morgan) di awal runtime.
    // Langkah O(N) ini menghemat jutaan siklus operasi di dalam DFS.
    for (int r = 0; r < n; ++r) {
      std::uint64_t row_holes = 0ULL;
      for (int c = 0; c < n; ++c) {
        if (grid[r][c] == 'H') {
          row_holes |= (1ULL << c);
        }
      }
      // allowed_mask hanya menyala (1) pada petak yang ada di dalam papan DAN bukan lubang
      allowed_mask[r] = full_mask & ~row_holes;
    }

    // Memesan ruang memori standar di awal agar heap tidak dibongkar-pasang
    results.reserve(10000);
  }

  void dfs(int row, std::uint64_t cols, std::uint64_t ld, std::uint64_t rd) {
    if (row == n) {
      // Emplace back langsung dari raw array ke vector
      results.emplace_back(board, board + n);
      return;
    }

    // LEBIH CEPAT: Kita hanya menggabungkan ancaman dinamis ratu,
    // lalu di-AND-kan dengan allowed_mask statis milik baris ini.
    std::uint64_t avail = allowed_mask[row] & ~(cols | ld | rd);

    while (avail != 0ULL) {
      const std::uint64_t p = avail & (~avail + 1ULL);
      avail ^= p;

      // Konversi bit mask ke indeks 0-based menggunakan instruksi hardware
      board[row] = __builtin_ctzll(p);

      // Lanjut ke baris berikutnya
      dfs(row + 1, cols | p, (ld | p) >> 1, (rd | p) << 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > 32) return {};

  // Inisiasi struct lokal (otomatis musnah saat fungsi selesai, 0 kebocoran memori)
  ExtremeHoledSolver solver(n, grid);

  // Mulai pencarian
  solver.dfs(0, 0ULL, 0ULL, 0ULL);

  return solver.results;
}
