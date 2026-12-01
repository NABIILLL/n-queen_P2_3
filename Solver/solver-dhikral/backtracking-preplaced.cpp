// Solver Pre-placed N-Queens menggunakan Backtracking + Bitmask (Bitwise).
// Ide:
// - Setiap bit ke-c pada uint32_t merepresentasikan kolom ke-c (1u << c).
// - Validasi konflik antar ratu pre-placed memakai bitmask (preCols, preD1, preD2).
// - Bangun mask `allowed[row]` untuk tiap baris yang sudah menyingkirkan kolom
//   yang diserang oleh ratu pre-placed.
// - Saat backtracking: `available = allowed[row] & ~(cols | ld | rd)` langsung
//   memberikan semua kolom aman dalam 1 operasi bitwise.
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

void dfsPreplaced(int row, int n, std::uint32_t cols, std::uint32_t ld,
                  std::uint32_t rd, std::uint32_t fullMask,
                  const std::vector<int>& fixedCol,
                  const std::vector<std::uint32_t>& allowed,
                  std::vector<int>& board,
                  std::vector<std::vector<int>>& results) {
  if (row == n) {
    results.push_back(board);
    NQ_SNAPSHOT(nq::queensOf(board),
                "solution " + std::to_string(results.size()));
    return;
  }

  // Jika baris ini berisi ratu pre-placed, langsung kunci pada kolomnya.
  if (fixedCol[row] != -1) {
    const std::uint32_t bit = 1u << fixedCol[row];
    if ((bit & (cols | ld | rd)) == 0u) {
      board[row] = fixedCol[row];
      dfsPreplaced(row + 1, n, cols | bit, (ld | bit) >> 1,
                   ((rd | bit) << 1) & fullMask, fullMask, fixedCol, allowed,
                   board, results);
    }
    return;
  }

  // Cari semua kolom aman di baris ini menggunakan operasi bitwise.
  std::uint32_t available = allowed[row] & ~(cols | ld | rd);
  while (available != 0u) {
    const std::uint32_t bit = available & (~available + 1u);  // ambil bit 1 terendah
    available &= available - 1u;                              // hapus bit 1 terendah
    board[row] = __builtin_ctz(bit);                          // indeks kolom dari bit
    dfsPreplaced(row + 1, n, cols | bit, (ld | bit) >> 1,
                 ((rd | bit) << 1) & fullMask, fullMask, fixedCol, allowed,
                 board, results);
  }
}

}  // namespace

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n >= 32) return results;

  const std::uint32_t fullMask = (1u << n) - 1u;
  std::vector<int> fixedCol(n, -1);
  std::uint32_t preCols = 0u;
  std::uint64_t preD1 = 0ULL;
  std::uint64_t preD2 = 0ULL;

  // 1. Validasi semua ratu pre-placed dan catat bitmask serangannya.
  for (const auto& q : preplaced) {
    const int r = q.first;
    const int c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return results;
    if (fixedCol[r] != -1) return results;

    const std::uint32_t colBit = 1u << c;
    const std::uint64_t d1Bit = 1ULL << (r - c + n - 1);
    const std::uint64_t d2Bit = 1ULL << (r + c);
    if ((preCols & colBit) != 0u || (preD1 & d1Bit) != 0ULL ||
        (preD2 & d2Bit) != 0ULL) {
      return results;
    }

    fixedCol[r] = c;
    preCols |= colBit;
    preD1 |= d1Bit;
    preD2 |= d2Bit;
  }

  // 2. Bangun mask kolom yang masih boleh diisi untuk setiap baris.
  std::vector<std::uint32_t> allowed(n, fullMask & ~preCols);
  for (int r = 0; r < n; ++r) {
    if (fixedCol[r] != -1) {
      allowed[r] = 1u << fixedCol[r];
      continue;
    }
    std::uint32_t blocked = 0u;
    for (const auto& q : preplaced) {
      const int dr = r - q.first;
      const int c1 = q.second + dr;
      const int c2 = q.second - dr;
      if (c1 >= 0 && c1 < n) blocked |= (1u << c1);
      if (c2 >= 0 && c2 < n) blocked |= (1u << c2);
    }
    allowed[r] &= ~blocked;
    if (allowed[r] == 0u) return results;
  }

  // 3. Jalankan backtracking + bitmask.
  std::vector<int> board(n, 0);
  dfsPreplaced(0, n, 0u, 0u, 0u, fullMask, fixedCol, allowed, board, results);
  return results;
}
