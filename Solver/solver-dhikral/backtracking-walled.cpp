// Solver Walled N-Queens menggunakan Backtracking + Bitmask (Bitwise).
// Ide:
// - Setiap baris dipecah oleh dinding ('W') menjadi segmen-segmen bitmask horizontal
//   (`rowSegments_[row]`), masing-masing boleh berisi maksimal 1 ratu.
// - Saat berpindah ke baris berikutnya, serangan yang mengenai dinding langsung
//   diputus menggunakan operasi bitwise `~wallMask_[row]`:
//     nextCols = (cols & ~wallMask_[row]) | rowQueens
//     nextLd   = ((ld  & ~wallMask_[row]) | rowQueens) >> 1
//     nextRd   = (((rd & ~wallMask_[row]) | rowQueens) << 1) & fullMask_
// - Branch-and-bound pruning: hentikan cabang jika ratu terpasang + sisa segmen
//   tidak mungkin menyamai `bestSize_`.
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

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
      // Selesai satu baris: potong serangan yang terhalang dinding, lalu geser ke baris bawah.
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

    // Pilihan 1: pasang 1 ratu pada posisi aman di segmen ini menggunakan bitmask.
    std::uint32_t available = rowSegments_[row][segIdx] & ~(cols | ld | rd);
    while (available != 0u) {
      const std::uint32_t bit = available & (~available + 1u);
      available &= available - 1u;
      const int col = __builtin_ctz(bit);
      current_.emplace_back(row, col);
      dfs(row, segIdx + 1, cols, ld, rd, rowQueens | bit);
      current_.pop_back();
    }

    // Pilihan 2: kosongkan segmen ini jika masih mungkin menyamai bestSize_.
    if (placed + remainingSegments - 1 >= bestSize_) {
      dfs(row, segIdx + 1, cols, ld, rd, rowQueens);
    }
  }
};

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n >= 32 || static_cast<int>(grid.size()) != n) return {};
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) != n) return {};
  }
  return WalledSolver(n, grid).run();
}
