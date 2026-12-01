#include <cstdint>
#include <vector>

#include "nqueens.h"

namespace {

void dfs(int row, int n, std::uint64_t cols, std::uint64_t ld,
         std::uint64_t rd, std::uint64_t fullMask,
         std::vector<int>& currentBoard,
         std::vector<std::vector<int>>& results) {
  if (row == n) {
    results.push_back(currentBoard);
    return;
  }

  std::uint64_t available = fullMask & ~(cols | ld | rd);
  while (available != 0) {
    const std::uint64_t bit = available & (~available + 1ULL);
    available &= available - 1;
    currentBoard[row] = __builtin_ctzll(bit);
    dfs(row + 1, n, cols | bit, (ld | bit) >> 1, (rd | bit) << 1,
        fullMask, currentBoard, results);
  }
}

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n >= 64) return results;

  std::vector<int> currentBoard(n, 0);
  const std::uint64_t fullMask = (1ULL << n) - 1;
  dfs(0, n, 0, 0, 0, fullMask, currentBoard, results);
  return results;
}
