#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

const int MAX_N = 31;

// Struct lokal (tanpa variabel global) agar setiap pemanggilan solveHoles
// memiliki state yang bersih dan deterministik di semua run.
struct HoledSolver {
  int n;
  std::uint32_t full_mask;
  int board[MAX_N] = {};
  std::uint32_t hole_mask[MAX_N] = {};
  std::vector<std::vector<int>> results;

  explicit HoledSolver(int size) : n(size), full_mask((1U << size) - 1U) {}

  // Backtracking DFS dengan bitmask; lubang memblokir penempatan ratu
  // pada barisnya saja dan tidak memblokir serangan ratu lainnya.
  void dfs(int row, std::uint32_t cols, std::uint32_t ld, std::uint32_t rd) {
    if (row == n) {
      results.emplace_back(board, board + n);
      return;
    }

    std::uint32_t avail = full_mask & ~(cols | ld | rd | hole_mask[row]);
    while (avail != 0U) {
      const std::uint32_t p = avail & (~avail + 1U);
      avail ^= p;

      board[row] = __builtin_ctz(p);
      dfs(row + 1, cols | p, (ld | p) >> 1, (rd | p) << 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > MAX_N || static_cast<int>(grid.size()) < n) {
    return {};
  }

  HoledSolver solver(n);

  // Petakan posisi lubang ('H') ke bitmask per baris (0-based, row first).
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) < n) {
      return {};
    }
    std::uint32_t mask = 0U;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'H') {
        mask |= (1U << c);
      }
    }
    // Jika satu baris penuh berisi lubang, tidak mungkin menempatkan N ratu.
    if (mask == solver.full_mask) {
      return {};
    }
    solver.hole_mask[r] = mask;
  }

  solver.dfs(0, 0U, 0U, 0U);
  return solver.results;
}