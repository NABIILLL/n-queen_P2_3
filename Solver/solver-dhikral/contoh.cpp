#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

// ---- Normal N-Queens (Backtracking + Bitmask) -------------------------------

void dfsNormal(int row, int n, std::uint32_t cols, std::uint32_t ld,
               std::uint32_t rd, std::uint32_t fullMask, bool mirror,
               std::vector<int>& board,
               std::vector<std::vector<int>>& results) {
  if (row == n) {
    results.push_back(board);
    NQ_SNAPSHOT(nq::queensOf(board),
                "solution " + std::to_string(results.size()));
    if (mirror) {
      std::vector<int> mirrored(n);
      for (int r = 0; r < n; ++r) {
        mirrored[r] = n - 1 - board[r];
      }
      results.push_back(std::move(mirrored));
      NQ_SNAPSHOT(nq::queensOf(results.back()),
                  "solution " + std::to_string(results.size()));
    }
    return;
  }

  std::uint32_t available = fullMask & ~(cols | ld | rd);
  while (available != 0u) {
    const std::uint32_t bit = available & (~available + 1u);
    available &= available - 1u;
    board[row] = __builtin_ctz(bit);
    dfsNormal(row + 1, n, cols | bit, (ld | bit) >> 1,
              ((rd | bit) << 1) & fullMask, fullMask, mirror, board, results);
  }
}

// ---- Pre-placed N-Queens (Backtracking + Bitmask) ---------------------------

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

  std::uint32_t available = allowed[row] & ~(cols | ld | rd);
  while (available != 0u) {
    const std::uint32_t bit = available & (~available + 1u);
    available &= available - 1u;
    board[row] = __builtin_ctz(bit);
    dfsPreplaced(row + 1, n, cols | bit, (ld | bit) >> 1,
                 ((rd | bit) << 1) & fullMask, fullMask, fixedCol, allowed,
                 board, results);
  }
}

// ---- Holes N-Queens (Backtracking + Bitmask) --------------------------------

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
    const std::uint32_t bit = available & (~available + 1u);
    available &= available - 1u;
    board[row] = __builtin_ctz(bit);
    dfsHoles(row + 1, n, cols | bit, (ld | bit) >> 1,
             ((rd | bit) << 1) & fullMask, fullMask, allowed, board, results);
  }
}

// ---- Walled N-Queens (Backtracking + Bitmask + Branch & Bound) --------------

using Board = std::vector<std::pair<int, int>>;

class WalledSolver {
 public:
  WalledSolver(int n, const std::vector<std::string>& grid)
      : n_(n),
        fullMask_((1u << n) - 1u),
        wallMask_(n, 0u),
        rowSegments_(n),
        suffixSegments_(n + 1, 0) {
    for (int r = 0; r < n_; ++r) {
      std::uint32_t currentSeg = 0u;
      for (int c = 0; c < n_; ++c) {
        if (grid[r][c] == 'W') {
          wallMask_[r] |= (1u << c);
          if (currentSeg != 0u) {
            rowSegments_[r].push_back(currentSeg);
            currentSeg = 0u;
          }
        } else {
          currentSeg |= (1u << c);
        }
      }
      if (currentSeg != 0u) {
        rowSegments_[r].push_back(currentSeg);
      }
    }

    for (int r = n_ - 1; r >= 0; --r) {
      suffixSegments_[r] =
          suffixSegments_[r + 1] + static_cast<int>(rowSegments_[r].size());
    }
    current_.reserve(static_cast<std::size_t>(suffixSegments_[0]));
  }

  std::vector<Board> run() {
    dfs(0, 0, 0u, 0u, 0u, 0u);
    return std::move(best_);
  }

 private:
  int n_;
  std::uint32_t fullMask_;
  std::vector<std::uint32_t> wallMask_;
  std::vector<std::vector<std::uint32_t>> rowSegments_;
  std::vector<int> suffixSegments_;
  Board current_;
  std::vector<Board> best_;
  int bestSize_ = 0;

  void dfs(int row, int segIdx, std::uint32_t cols, std::uint32_t ld,
           std::uint32_t rd, std::uint32_t rowQueens) {
    if (row == n_) {
      const int placed = static_cast<int>(current_.size());
      if (placed > bestSize_) {
        bestSize_ = placed;
        best_.clear();
        best_.push_back(current_);
        NQ_SNAPSHOT(current_, "new record: " + std::to_string(bestSize_) +
                                  " queens");
      } else if (placed == bestSize_) {
        best_.push_back(current_);
        NQ_SNAPSHOT(current_, "another board with " +
                                  std::to_string(bestSize_) + " queens");
      }
      return;
    }

    const int segCount = static_cast<int>(rowSegments_[row].size());
    if (segIdx == segCount) {
      const std::uint32_t passMask = ~wallMask_[row];
      const std::uint32_t nextCols = (cols & passMask) | rowQueens;
      const std::uint32_t nextLd = ((ld & passMask) | rowQueens) >> 1;
      const std::uint32_t nextRd =
          (((rd & passMask) | rowQueens) << 1) & fullMask_;
      dfs(row + 1, 0, nextCols, nextLd, nextRd, 0u);
      return;
    }

    const int remainingSegments = suffixSegments_[row] - segIdx;
    const int placed = static_cast<int>(current_.size());
    if (placed + remainingSegments < bestSize_) {
      return;
    }

    std::uint32_t available = rowSegments_[row][segIdx] & ~(cols | ld | rd);
    while (available != 0u) {
      const std::uint32_t bit = available & (~available + 1u);
      available &= available - 1u;
      const int col = __builtin_ctz(bit);
      current_.emplace_back(row, col);
      dfs(row, segIdx + 1, cols, ld, rd, rowQueens | bit);
      current_.pop_back();
    }

    if (placed + remainingSegments - 1 >= bestSize_) {
      dfs(row, segIdx + 1, cols, ld, rd, rowQueens);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n >= 32) return results;

  const std::uint32_t fullMask = (1u << n) - 1u;
  std::vector<int> board(n, 0);

  const int half = n / 2;
  for (int col = 0; col < half; ++col) {
    const std::uint32_t bit = 1u << col;
    board[0] = col;
    dfsNormal(1, n, bit, bit >> 1, (bit << 1) & fullMask, fullMask, true, board,
              results);
  }

  if ((n & 1) != 0) {
    const int mid = half;
    const std::uint32_t bit = 1u << mid;
    board[0] = mid;
    dfsNormal(1, n, bit, bit >> 1, (bit << 1) & fullMask, fullMask, false,
              board, results);
  }

  return results;
}

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n >= 32) return results;

  const std::uint32_t fullMask = (1u << n) - 1u;
  std::vector<int> fixedCol(n, -1);
  std::uint32_t preCols = 0u;
  std::uint64_t preD1 = 0ULL;
  std::uint64_t preD2 = 0ULL;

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

  std::vector<int> board(n, 0);
  dfsPreplaced(0, n, 0u, 0u, 0u, fullMask, fixedCol, allowed, board, results);
  return results;
}

std::vector<std::vector<int>> solveHoles(
    int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n >= 32 || static_cast<int>(grid.size()) != n) return results;

  const std::uint32_t fullMask = (1u << n) - 1u;
  std::vector<std::uint32_t> allowed(n, 0u);
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) != n) return results;
    std::uint32_t mask = 0u;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'H') {
        mask |= (1u << c);
      }
    }
    if (mask == 0u) return results;
    allowed[r] = mask;
  }

  std::vector<int> board(n, 0);
  dfsHoles(0, n, 0u, 0u, 0u, fullMask, allowed, board, results);
  return results;
}

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n >= 32 || static_cast<int>(grid.size()) != n) return {};
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) != n) return {};
  }
  return WalledSolver(n, grid).run();
}
