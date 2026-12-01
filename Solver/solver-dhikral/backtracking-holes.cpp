// Solver Holes N-Queens menggunakan Backtracking + Bitmask (Bitwise).
// Ide:
// - Ratu tidak boleh diletakkan di lubang ('H'), tetapi serangan tetap menembus lubang.
// - Setiap baris disimpan sebagai bitmask `allowed[row]`: bit c = 1 jika sel bebas,
//   bit c = 0 jika sel adalah lubang ('H').
// - Saat backtracking: `available = allowed[row] & ~(cols | ld | rd)` langsung
//   memfilter lubang sekaligus kolom/diagonal yang sedang diserang.
#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

void dfsHoles(int row, int n, std::uint32_t cols, std::uint32_t ld,
              std::uint32_t rd, std::uint32_t fullMask,
              const std::vector<std::uint32_t>& allowed,
              std::vector<int>& board,
              std::vector<std::vector<int>>& results) {
  if (row == n) {
    results.push_back(board);
    NQ_SNAPSHOT(nq::queensOf(board),
                "solution " + std::to_string(results.size()));
    return;
  }

  std::uint32_t available = allowed[row] & ~(cols | ld | rd);
  while (available != 0u) {
    const std::uint32_t bit = available & (~available + 1u);  // ambil bit 1 terendah
    available &= available - 1u;                              // hapus bit 1 terendah
    board[row] = __builtin_ctz(bit);                          // indeks kolom dari bit
    dfsHoles(row + 1, n, cols | bit, (ld | bit) >> 1,
             ((rd | bit) << 1) & fullMask, fullMask, allowed, board, results);
  }
}

}  // namespace

std::vector<std::vector<int>> solveHoles(
    int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n >= 32 || static_cast<int>(grid.size()) != n) return results;

  const std::uint32_t fullMask = (1u << n) - 1u;
  std::vector<std::uint32_t> allowed(n, 0u);

  // Bangun bitmask sel bebas (bukan 'H') untuk setiap baris.
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) != n) return results;
    std::uint32_t mask = 0u;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'H') {
        mask |= (1u << c);
      }
    }
    if (mask == 0u) return results;  // baris penuh lubang -> tidak ada solusi
    allowed[r] = mask;
  }

  std::vector<int> board(n, 0);
  dfsHoles(0, n, 0u, 0u, 0u, fullMask, allowed, board, results);
  return results;
}
