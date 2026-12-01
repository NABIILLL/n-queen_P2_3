#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

const int MAX_N = 16;
const int MAX_SEGS_PER_ROW = (MAX_N + 1) / 2;
const int MAX_CELLS = MAX_N * MAX_N;

using Board = std::vector<std::pair<int, int>>;

// Two-phase Bitmask Backtracking + Branch-and-Bound untuk Walled N-Queens:
// - Fase 1: cari jumlah ratu maksimum (best_count) tanpa alokasi papan,
//           dengan pruning ketat (placed_count + ub <= best_count).
// - Fase 2: kumpulkan seluruh papan yang tepat mencapai best_count,
//           sehingga tidak ada alokasi memori terbuang untuk papan suboptimal.
struct WalledSolver {
  int n;
  int last_row;
  std::uint32_t full_mask;
  std::uint32_t free_mask[MAX_N] = {};
  std::uint32_t seg_mask[MAX_N][MAX_SEGS_PER_ROW] = {};
  int seg_count[MAX_N] = {};

  int row_segs_after[MAX_N] = {};
  int col_segs_after[MAX_N] = {};
  int ld_segs_after[MAX_N] = {};
  int rd_segs_after[MAX_N] = {};

  int cur_r[MAX_CELLS] = {};
  int cur_c[MAX_CELLS] = {};
  int best_count = 0;
  std::vector<Board> results;

  explicit WalledSolver(int size)
      : n(size), last_row(size - 1), full_mask((1U << size) - 1U) {}

  inline int upperBound(int row, std::uint32_t fmask, std::uint32_t cols,
                        std::uint32_t ld, std::uint32_t rd) const {
    int ub = __builtin_popcount(fmask & ~cols) + col_segs_after[row];
    const int ub_ld = __builtin_popcount(fmask & ~ld) + ld_segs_after[row];
    if (ub_ld < ub) ub = ub_ld;
    const int ub_rd = __builtin_popcount(fmask & ~rd) + rd_segs_after[row];
    if (ub_rd < ub) ub = ub_rd;
    return ub;
  }

  // ---- FASE 1: Cari nilai maksimum best_count (tanpa alokasi papan) ----
  void findMaxSeg(int row, int seg_idx, int sc, std::uint32_t avail,
                  int rem_avail_segs, std::uint32_t cols, std::uint32_t ld,
                  std::uint32_t rd, std::uint32_t row_placed, int placed_count) {
    if (seg_idx == sc) {
      const std::uint32_t fmask = free_mask[row];
      findMaxRow(row + 1, (cols | row_placed) & fmask,
                 ((ld | row_placed) & fmask) >> 1,
                 (((rd | row_placed) & fmask) << 1) & full_mask, placed_count);
      return;
    }

    if (placed_count + rem_avail_segs + row_segs_after[row] <= best_count) {
      return;
    }

    std::uint32_t cand = seg_mask[row][seg_idx] & avail;
    if (cand != 0U) {
      while (cand != 0U) {
        const std::uint32_t p = cand & (~cand + 1U);
        cand ^= p;
        findMaxSeg(row, seg_idx + 1, sc, avail, rem_avail_segs - 1, cols, ld, rd,
                   row_placed | p, placed_count + 1);
      }
      if (placed_count + (rem_avail_segs - 1) + row_segs_after[row] > best_count) {
        findMaxSeg(row, seg_idx + 1, sc, avail, rem_avail_segs - 1, cols, ld, rd,
                   row_placed, placed_count);
      }
    } else {
      findMaxSeg(row, seg_idx + 1, sc, avail, rem_avail_segs, cols, ld, rd,
                 row_placed, placed_count);
    }
  }

  void findMaxRow(int row, std::uint32_t cols, std::uint32_t ld,
                  std::uint32_t rd, int placed_count) {
    const std::uint32_t fmask = free_mask[row];
    const std::uint32_t avail = fmask & ~(cols | ld | rd);
    const int sc = seg_count[row];

    // Baris terakhir: maksimum langsung = placed_count + jumlah segmen tersedia.
    if (row == last_row) {
      int add = 0;
      for (int i = 0; i < sc; ++i) {
        if ((seg_mask[row][i] & avail) != 0U) ++add;
      }
      if (placed_count + add > best_count) {
        best_count = placed_count + add;
      }
      return;
    }

    if (placed_count + upperBound(row, fmask, cols, ld, rd) <= best_count) {
      return;
    }

    if (sc == 1) {
      if (avail != 0U) {
        if (placed_count + 1 + row_segs_after[row] <= best_count) return;
        std::uint32_t cand = avail;
        while (cand != 0U) {
          const std::uint32_t p = cand & (~cand + 1U);
          cand ^= p;
          findMaxRow(row + 1, (cols | p) & fmask, ((ld | p) & fmask) >> 1,
                     (((rd | p) & fmask) << 1) & full_mask, placed_count + 1);
        }
      }
      if (placed_count + row_segs_after[row] > best_count) {
        findMaxRow(row + 1, cols & fmask, (ld & fmask) >> 1,
                   ((rd & fmask) << 1) & full_mask, placed_count);
      }
      return;
    }

    int avail_segs = 0;
    for (int i = 0; i < sc; ++i) {
      if ((seg_mask[row][i] & avail) != 0U) ++avail_segs;
    }

    if (placed_count + avail_segs + row_segs_after[row] <= best_count) {
      return;
    }

    if (avail_segs == 0) {
      findMaxRow(row + 1, cols & fmask, (ld & fmask) >> 1,
                 ((rd & fmask) << 1) & full_mask, placed_count);
      return;
    }

    findMaxSeg(row, 0, sc, avail, avail_segs, cols, ld, rd, 0U, placed_count);
  }

  // ---- FASE 2: Kumpulkan semua papan dengan jumlah ratu == best_count ----
  inline void recordBoard(int placed_count) {
    Board board;
    board.reserve(static_cast<size_t>(placed_count));
    for (int i = 0; i < placed_count; ++i) {
      board.emplace_back(cur_r[i], cur_c[i]);
    }
    results.push_back(std::move(board));
  }

  void collectLastRow(int seg_idx, int sc, std::uint32_t avail,
                      int rem_avail_segs, int placed_count) {
    if (seg_idx == sc) {
      if (placed_count == best_count) {
        recordBoard(placed_count);
      }
      return;
    }
    if (placed_count + rem_avail_segs < best_count) return;

    std::uint32_t cand = seg_mask[last_row][seg_idx] & avail;
    if (cand != 0U) {
      while (cand != 0U) {
        const std::uint32_t p = cand & (~cand + 1U);
        cand ^= p;
        cur_r[placed_count] = last_row;
        cur_c[placed_count] = __builtin_ctz(p);
        collectLastRow(seg_idx + 1, sc, avail, rem_avail_segs - 1, placed_count + 1);
      }
      if (placed_count + (rem_avail_segs - 1) >= best_count) {
        collectLastRow(seg_idx + 1, sc, avail, rem_avail_segs - 1, placed_count);
      }
    } else {
      collectLastRow(seg_idx + 1, sc, avail, rem_avail_segs, placed_count);
    }
  }

  void collectSeg(int row, int seg_idx, int sc, std::uint32_t avail,
                  int rem_avail_segs, std::uint32_t cols, std::uint32_t ld,
                  std::uint32_t rd, std::uint32_t row_placed, int placed_count) {
    if (seg_idx == sc) {
      const std::uint32_t fmask = free_mask[row];
      collectRow(row + 1, (cols | row_placed) & fmask,
                 ((ld | row_placed) & fmask) >> 1,
                 (((rd | row_placed) & fmask) << 1) & full_mask, placed_count);
      return;
    }

    if (placed_count + rem_avail_segs + row_segs_after[row] < best_count) {
      return;
    }

    std::uint32_t cand = seg_mask[row][seg_idx] & avail;
    if (cand != 0U) {
      while (cand != 0U) {
        const std::uint32_t p = cand & (~cand + 1U);
        cand ^= p;
        cur_r[placed_count] = row;
        cur_c[placed_count] = __builtin_ctz(p);
        collectSeg(row, seg_idx + 1, sc, avail, rem_avail_segs - 1, cols, ld, rd,
                   row_placed | p, placed_count + 1);
      }
      if (placed_count + (rem_avail_segs - 1) + row_segs_after[row] >= best_count) {
        collectSeg(row, seg_idx + 1, sc, avail, rem_avail_segs - 1, cols, ld, rd,
                   row_placed, placed_count);
      }
    } else {
      collectSeg(row, seg_idx + 1, sc, avail, rem_avail_segs, cols, ld, rd,
                 row_placed, placed_count);
    }
  }

  void collectRow(int row, std::uint32_t cols, std::uint32_t ld,
                  std::uint32_t rd, int placed_count) {
    const std::uint32_t fmask = free_mask[row];
    const std::uint32_t avail = fmask & ~(cols | ld | rd);
    const int sc = seg_count[row];

    if (row == last_row) {
      if (sc == 1) {
        if (placed_count == best_count) {
          recordBoard(placed_count);
        } else if (placed_count + 1 == best_count && avail != 0U) {
          std::uint32_t cand = avail;
          while (cand != 0U) {
            const std::uint32_t p = cand & (~cand + 1U);
            cand ^= p;
            cur_r[placed_count] = last_row;
            cur_c[placed_count] = __builtin_ctz(p);
            recordBoard(placed_count + 1);
          }
        }
        return;
      }

      int avail_segs = 0;
      for (int i = 0; i < sc; ++i) {
        if ((seg_mask[last_row][i] & avail) != 0U) ++avail_segs;
      }
      if (placed_count + avail_segs >= best_count) {
        collectLastRow(0, sc, avail, avail_segs, placed_count);
      }
      return;
    }

    if (placed_count + upperBound(row, fmask, cols, ld, rd) < best_count) {
      return;
    }

    if (sc == 1) {
      if (avail != 0U && placed_count + 1 + row_segs_after[row] >= best_count) {
        std::uint32_t cand = avail;
        while (cand != 0U) {
          const std::uint32_t p = cand & (~cand + 1U);
          cand ^= p;
          cur_r[placed_count] = row;
          cur_c[placed_count] = __builtin_ctz(p);
          collectRow(row + 1, (cols | p) & fmask, ((ld | p) & fmask) >> 1,
                     (((rd | p) & fmask) << 1) & full_mask, placed_count + 1);
        }
      }
      if (placed_count + row_segs_after[row] >= best_count) {
        collectRow(row + 1, cols & fmask, (ld & fmask) >> 1,
                   ((rd & fmask) << 1) & full_mask, placed_count);
      }
      return;
    }

    int avail_segs = 0;
    for (int i = 0; i < sc; ++i) {
      if ((seg_mask[row][i] & avail) != 0U) ++avail_segs;
    }

    if (placed_count + avail_segs + row_segs_after[row] < best_count) {
      return;
    }

    if (avail_segs == 0) {
      collectRow(row + 1, cols & fmask, (ld & fmask) >> 1,
                 ((rd & fmask) << 1) & full_mask, placed_count);
      return;
    }

    collectSeg(row, 0, sc, avail, avail_segs, cols, ld, rd, 0U, placed_count);
  }
};

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > MAX_N || static_cast<int>(grid.size()) < n) {
    return {};
  }

  WalledSolver solver(n);

  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) < n) {
      return {};
    }
    std::uint32_t fmask = 0U;
    std::uint32_t cur_seg = 0U;
    int sc = 0;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'W') {
        const std::uint32_t bit = 1U << c;
        fmask |= bit;
        cur_seg |= bit;
      } else if (cur_seg != 0U) {
        solver.seg_mask[r][sc++] = cur_seg;
        cur_seg = 0U;
      }
    }
    if (cur_seg != 0U) {
      solver.seg_mask[r][sc++] = cur_seg;
    }
    solver.free_mask[r] = fmask;
    solver.seg_count[r] = sc;
  }

  for (int r = n - 2; r >= 0; --r) {
    const std::uint32_t prev_free = solver.free_mask[r];
    const std::uint32_t next_free = solver.free_mask[r + 1];

    solver.row_segs_after[r] = solver.row_segs_after[r + 1] + solver.seg_count[r + 1];
    solver.col_segs_after[r] =
        solver.col_segs_after[r + 1] + __builtin_popcount(next_free & ~prev_free);
    solver.rd_segs_after[r] =
        solver.rd_segs_after[r + 1] + __builtin_popcount(next_free & ~(prev_free << 1));
    solver.ld_segs_after[r] =
        solver.ld_segs_after[r + 1] + __builtin_popcount(next_free & ~(prev_free >> 1));
  }

  // Fase 1: temukan jumlah ratu maksimum.
  solver.findMaxRow(0, 0U, 0U, 0U, 0);

  // Jika papan seluruhnya wall, best_count == 0 -> kembalikan 1 papan kosong.
  if (solver.best_count == 0) {
    return {{}};
  }

  // Fase 2: kumpulkan seluruh papan optimal tanpa alokasi papan suboptimal.
  solver.collectRow(0, 0U, 0U, 0U, 0);
  return solver.results;
}
