#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

// Exact Solver Holes N-Queens:
// - Space-minimal seperti walled-3: 0 global scope, uint8_t/uint16_t stack state,
//   tanpa penulisan array stack tak terpakai (MemoryProbe), dan lazy exact reserve.
// - Kecepatan maksimal seperti preplaced-4 & normal-6:
//   1. Fast-Path D4 (H == 0, atau sparse H):
//      Dihedral D4 (8x) + Border Masking + Early Transpose Pruning + Parent Lookahead
//      + Penultimate Unroll + In-place Emit (tanpa tmp[16]).
//   2. General Path (H > 0):
//      Bitmask 32-bit Global Diagonals (d1, d2) + Dynamic MRV + Iterative Unit Propagation
//      (Naked Singles + Hidden Singles + Column-Union) + Vertical-Symmetry Auto-Transpose
//      + Horizontal Symmetry Breaking.
std::vector<std::vector<int>> solveHoles(
    int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n > 16 || static_cast<int>(grid.size()) < n) return results;

  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) < n) return results;
  }

  if (n == 1) {
    if (grid[0][0] != 'H') results.push_back({0});
    return results;
  }
  if (n <= 3) return results;

  const int m = n - 1;
  const std::uint32_t full = (1U << n) - 1U;

  auto reverseMask = [n](std::uint32_t x) -> std::uint16_t {
    x = ((x & 0x5555U) << 1) | ((x >> 1) & 0x5555U);
    x = ((x & 0x3333U) << 2) | ((x >> 2) & 0x3333U);
    x = ((x & 0x0F0FU) << 4) | ((x >> 4) & 0x0F0FU);
    x = ((x & 0x00FFU) << 8) | ((x >> 8) & 0x00FFU);
    return static_cast<std::uint16_t>(x >> (16 - n));
  };

  // Scan papan di register tanpa menulis array stack apa pun terlebih dahulu.
  int holeCount = 0;
  int minRowFree = n;
  std::uint32_t colUnion = 0U;
  bool horizSym = true;

  for (int r = 0; r < n; ++r) {
    std::uint32_t rowAllowed = 0U;
    int freeInRow = 0;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'H') {
        rowAllowed |= (1U << c);
        ++freeInRow;
      } else {
        ++holeCount;
      }
    }
    if (rowAllowed == 0U) return results;  // Baris penuh lubang -> 0 solusi.
    if (freeInRow < minRowFree) minRowFree = freeInRow;
    if (rowAllowed != reverseMask(rowAllowed)) horizSym = false;
    colUnion |= rowAllowed;
  }
  if (colUnion != full) return results;  // Ada kolom penuh lubang -> 0 solusi.

  int minColFree = n;
  if (holeCount > 0) {
    for (int c = 0; c < n; ++c) {
      int freeInCol = 0;
      for (int r = 0; r < n; ++r) {
        if (grid[r][c] != 'H') ++freeInCol;
      }
      if (freeInCol < minColFree) minColFree = freeInCol;
    }
  }

  // Batas atas kapasitas vector luar (pakai if/else if tunggal agar minim .rodata).
  std::size_t maxCap = 0U;
  if (n <= 6) maxCap = 10U;
  else if (n == 7) maxCap = 40U;
  else if (n == 8) maxCap = 92U;
  else if (n == 9) maxCap = 352U;
  else if (n == 10) maxCap = 724U;
  else if (n == 11) maxCap = 2680U;
  else if (n == 12) maxCap = 14200U;

  // ---- FAST PATH: D4 Symmetry (H == 0, atau sparse holes di mana D4 menang) ----
  const bool useD4 =
      (holeCount == 0) ||
      (n <= 12 && !horizSym && holeCount <= 14 && minRowFree >= 7 && minColFree >= 7) ||
      (n <= 12 && horizSym && holeCount <= 6 && minRowFree >= 7 && minColFree >= 7) ||
      (n > 12 && holeCount <= 4 && minRowFree >= n - 2 && minColFree >= n - 2);

  if (useD4) {
    struct D4HolesSolver {
      int n, m, penult, d;
      std::uint32_t holeRows;
      std::size_t maxCap;
      std::uint16_t rowAllow[16];
      std::uint16_t rowBit[16];
      std::uint16_t holeMask[16];
      std::uint8_t b[16];
      std::uint8_t tr[16];
      std::vector<std::vector<int>>* out;

      inline void emitIfValid(const std::uint8_t* src) {
        std::uint32_t hr = holeRows;
        while (hr != 0U) {
          const int r = __builtin_ctz(hr);
          hr &= hr - 1U;
          if ((holeMask[r] & (1U << src[r])) != 0U) return;
        }
        if (out->empty() && maxCap != 0U) out->reserve(maxCap);
        out->emplace_back(src, src + n);
      }

      inline void pushMirrorPair(std::uint8_t* src) {
        emitIfValid(src);
        for (int r = 0; r < n; ++r) src[r] = static_cast<std::uint8_t>(m - src[r]);
        emitIfValid(src);
      }

      inline void pushFour(std::uint8_t* src) {
        emitIfValid(src);
        for (int r = 0; r < n; ++r) src[r] = static_cast<std::uint8_t>(m - src[r]);
        emitIfValid(src);
        for (int l = 0, r = m; l < r; ++l, --r) {
          const std::uint8_t t = src[l];
          src[l] = src[r];
          src[r] = t;
        }
        emitIfValid(src);
        for (int r = 0; r < n; ++r) src[r] = static_cast<std::uint8_t>(m - src[r]);
        emitIfValid(src);
      }

      inline int cmpT(const std::uint8_t* src, bool flipV, bool flipH) const {
        for (int r = 1; r < n; ++r) {
          const int c = src[flipV ? (m - r) : r];
          const int v = flipH ? (m - c) : c;
          if (v != b[r]) return v - b[r];
        }
        return 0;
      }

      __attribute__((noinline)) void emit() {
        for (int r = 0; r < n; ++r) {
          const int c = __builtin_ctz(rowBit[r]);
          b[r] = static_cast<std::uint8_t>(c);
          tr[c] = static_cast<std::uint8_t>(r);
        }
        if (d == 0) {
          if (tr[1] == b[1] && cmpT(tr, false, false) < 0) return;
          pushFour(b);
          pushFour(tr);
          return;
        }
        const int md = m - d;
        const int bm = b[m], t0 = tr[0], tm = tr[m];
        if (bm != d && bm != md && t0 != d && t0 != md && tm != d && tm != md) {
          pushFour(b);
          pushFour(tr);
          return;
        }
        if (bm == d && cmpT(b, true, false) < 0) return;
        int c3 = 1;
        if (bm == md) {
          c3 = cmpT(b, true, true);
          if (c3 < 0) return;
        }
        if (t0 == d && cmpT(tr, false, false) < 0) return;
        int c5 = 1;
        if (t0 == md) {
          c5 = cmpT(tr, false, true);
          if (c5 < 0) return;
        }
        if (tm == d && cmpT(tr, true, false) < 0) return;
        if (tm == md && cmpT(tr, true, true) < 0) return;

        if (c5 == 0) {
          pushMirrorPair(b);
        } else if (c3 == 0) {
          pushMirrorPair(b);
          pushMirrorPair(tr);
        } else {
          pushFour(b);
          pushFour(tr);
        }
      }

      void dfs(int row, std::uint32_t cols, std::uint32_t ld, std::uint32_t rd,
               std::uint32_t avail) {
        if (row == penult) {
          const std::uint32_t lastAllow = rowAllow[m];
          const std::uint32_t b1 = avail & (~avail + 1U);
          const std::uint32_t l1 =
              lastAllow & ~((cols | b1) | ((ld | b1) >> 1) | ((rd | b1) << 1));
          if (l1 != 0U) {
            rowBit[row] = static_cast<std::uint16_t>(b1);
            rowBit[m] = static_cast<std::uint16_t>(l1);
            emit();
          }
          const std::uint32_t b2 = avail ^ b1;
          if (b2 != 0U) {
            const std::uint32_t l2 =
                lastAllow & ~((cols | b2) | ((ld | b2) >> 1) | ((rd | b2) << 1));
            if (l2 != 0U) {
              rowBit[row] = static_cast<std::uint16_t>(b2);
              rowBit[m] = static_cast<std::uint16_t>(l2);
              emit();
            }
          }
          return;
        }
        const std::uint32_t nextAllow = rowAllow[row + 1];
        do {
          const std::uint32_t bit = avail & (~avail + 1U);
          avail ^= bit;
          const std::uint32_t nc = cols | bit;
          const std::uint32_t nl = (ld | bit) >> 1;
          const std::uint32_t nr = (rd | bit) << 1;
          const std::uint32_t nav = nextAllow & ~(nc | nl | nr);
          if (nav != 0U) {
            rowBit[row] = static_cast<std::uint16_t>(bit);
            dfs(row + 1, nc, nl, nr, nav);
          }
        } while (avail != 0U);
      }
    };

    D4HolesSolver s;
    s.n = n;
    s.m = m;
    s.penult = n - 2;
    s.holeRows = 0U;
    s.maxCap = maxCap;
    s.out = &results;
    if (holeCount > 0) {
      for (int r = 0; r < n; ++r) {
        std::uint16_t hm = 0U;
        for (int c = 0; c < n; ++c) {
          if (grid[r][c] == 'H') hm |= static_cast<std::uint16_t>(1U << c);
        }
        if (hm != 0U) {
          s.holeMask[r] = hm;
          s.holeRows |= (1U << r);
        }
      }
    }

    s.d = 0;
    s.rowBit[0] = 1U;
    for (int r = 0; r < n; ++r) s.rowAllow[r] = static_cast<std::uint16_t>(full);
    const std::uint16_t noCol1 = static_cast<std::uint16_t>(full & ~2U);
    for (int c1 = 2; c1 < m; ++c1) {
      if (c1 > 2) s.rowAllow[c1 - 1] = noCol1;
      const std::uint32_t b1 = 1U << c1;
      s.rowBit[1] = static_cast<std::uint16_t>(b1);
      const std::uint32_t c2 = 1U | b1, l2 = b1 >> 1, r2 = (2U | b1) << 1;
      const std::uint32_t av2 = s.rowAllow[2] & ~(c2 | l2 | r2);
      if (av2 != 0U) s.dfs(2, c2, l2, r2, av2);
    }

    const std::uint32_t innerCols = full & ~(1U | (1U << m));
    const int half = n >> 1;
    for (int d = 1; d < half; ++d) {
      s.d = d;
      const int md = m - d;
      for (int r = 1; r < m; ++r) {
        s.rowAllow[r] =
            static_cast<std::uint16_t>((r < d || r > md) ? innerCols : full);
      }
      const std::uint16_t baseLast =
          static_cast<std::uint16_t>(((1U << (n - 2 * d)) - 1U) << d);
      s.rowAllow[m] = baseLast;
      const std::uint32_t b0 = 1U << d;
      s.rowBit[0] = static_cast<std::uint16_t>(b0);
      std::uint32_t av1 = s.rowAllow[1] & ~(b0 | (b0 >> 1) | (b0 << 1));
      if (d == 1 && n >= 5) {
        while (av1 != 0U) {
          const std::uint32_t b1 = av1 & (~av1 + 1U);
          av1 ^= b1;
          s.rowBit[1] = static_cast<std::uint16_t>(b1);
          s.rowAllow[m] = (b1 == (1U << m))
                              ? static_cast<std::uint16_t>(1U << (m - 1))
                              : baseLast;
          const std::uint32_t c2 = b0 | b1;
          const std::uint32_t l2 = ((b0 >> 1) | b1) >> 1;
          const std::uint32_t r2 = ((b0 << 1) | b1) << 1;
          const std::uint32_t av2 = s.rowAllow[2] & ~(c2 | l2 | r2);
          if (av2 != 0U) s.dfs(2, c2, l2, r2, av2);
        }
      } else if (av1 != 0U) {
        s.dfs(1, b0, b0 >> 1, b0 << 1, av1);
      }
    }
    return results;
  }

  // ---- GENERAL PATH: MRV + Unit Propagation + Auto-Transpose + Symmetry ----
  struct MRVHolesSolver {
    int n;
    int m;
    bool transposed;
    std::uint32_t full;
    std::uint32_t leftHalfMask;
    std::size_t maxCap;
    std::uint16_t allowed[16];
    std::uint8_t board[16];
    std::vector<std::vector<int>>* out;

    __attribute__((noinline)) void emit(bool emitMirror) {
      if (out->empty() && maxCap != 0U) out->reserve(maxCap);
      if (!transposed) {
        out->emplace_back(board, board + n);
        if (emitMirror) {
          for (int r = 0; r < n; ++r) {
            board[r] = static_cast<std::uint8_t>(m - board[r]);
          }
          out->emplace_back(board, board + n);
          for (int r = 0; r < n; ++r) {
            board[r] = static_cast<std::uint8_t>(m - board[r]);
          }
        }
      } else {
        std::uint8_t t[16];
        for (int r = 0; r < n; ++r) t[board[r]] = static_cast<std::uint8_t>(r);
        out->emplace_back(t, t + n);
        if (emitMirror) {
          for (int r = 0; r < n; ++r) {
            t[m - board[r]] = static_cast<std::uint8_t>(r);
          }
          out->emplace_back(t, t + n);
        }
      }
    }

    void dfs(std::uint32_t remRows, std::uint32_t cols, std::uint32_t d1,
             std::uint32_t d2, int symState) {
      // Iterative Unit Propagation (Naked Singles + Hidden Singles) tanpa rekursi.
      while (remRows != 0U) {
        std::uint32_t scan = remRows;
        std::uint32_t once = 0U;
        std::uint32_t twice = 0U;
        int bestRow = -1;
        std::uint32_t bestAv = 0U;
        int bestCnt = 100;
        bool propagated = false;

        while (scan != 0U) {
          const std::uint32_t rBit = scan & (~scan + 1U);
          scan ^= rBit;
          const int r = __builtin_ctz(rBit);
          const std::uint32_t av =
              allowed[r] & ~(cols | (d1 >> r) | (d2 >> (m - r)));

          if (av == 0U) return;  // Dead-end terdeteksi seketika.

          if ((av & (av - 1U)) == 0U) {
            // Naked Single: hanya 1 petak legal pada baris r -> pasang langsung.
            const int c = __builtin_ctz(av);
            board[r] = static_cast<std::uint8_t>(c);
            remRows ^= rBit;
            cols |= av;
            d1 |= (av << r);
            d2 |= (av << (m - r));
            propagated = true;
            break;
          }

          twice |= (once & av);
          once |= av;

          const int cnt = __builtin_popcount(av);
          if (cnt < bestCnt) {
            bestCnt = cnt;
            bestRow = r;
            bestAv = av;
          }
        }

        if (propagated) continue;

        // Column-Union Check: semua kolom yang tersisa wajib tercakup minimal 1 baris.
        if (once != (full & ~cols)) return;

        // Hidden Single pada kolom (hanya saat symState != 0 agar simetri terjaga).
        if (symState != 0) {
          const std::uint32_t uniqueCols = once & ~twice;
          if (uniqueCols != 0U) {
            const std::uint32_t uc = uniqueCols & (~uniqueCols + 1U);
            std::uint32_t findScan = remRows;
            while (findScan != 0U) {
              const std::uint32_t rBit = findScan & (~findScan + 1U);
              findScan ^= rBit;
              const int r = __builtin_ctz(rBit);
              const std::uint32_t av =
                  allowed[r] & ~(cols | (d1 >> r) | (d2 >> (m - r)));
              if ((av & uc) != 0U) {
                board[r] = static_cast<std::uint8_t>(__builtin_ctz(uc));
                remRows ^= rBit;
                cols |= uc;
                d1 |= (uc << r);
                d2 |= (uc << (m - r));
                propagated = true;
                break;
              }
            }
            if (propagated) continue;
          }
        }

        // Branching pada baris MRV (bestRow) dengan kandidat paling sedikit.
        const std::uint32_t nextRem = remRows ^ (1U << bestRow);
        std::uint32_t cand =
            (symState == 0) ? (bestAv & leftHalfMask) : bestAv;
        while (cand != 0U) {
          const std::uint32_t p = cand & (~cand + 1U);
          cand ^= p;
          const int c = __builtin_ctz(p);
          board[bestRow] = static_cast<std::uint8_t>(c);
          int nextSym = symState;
          if (symState == 0 && (c << 1) < m) nextSym = 1;
          dfs(nextRem, cols | p, d1 | (p << bestRow),
              d2 | (p << (m - bestRow)), nextSym);
        }
        return;
      }

      // Seluruh baris terisi.
      emit(symState == 1);
    }
  };

  MRVHolesSolver solver;
  solver.n = n;
  solver.m = m;
  solver.transposed = false;
  solver.full = full;
  solver.leftHalfMask = (1U << ((n + 1) >> 1)) - 1U;
  solver.maxCap = maxCap;
  solver.out = &results;

  for (int r = 0; r < n; ++r) {
    std::uint16_t rowAllowed = 0U;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'H') rowAllowed |= static_cast<std::uint16_t>(1U << c);
    }
    solver.allowed[r] = rowAllowed;
  }

  // Jika tidak simetris horizontal tapi simetris vertikal, transpose agar simetri aktif.
  if (!horizSym) {
    bool vertSym = true;
    for (int r = 0; r < (n >> 1); ++r) {
      if (solver.allowed[r] != solver.allowed[m - r]) {
        vertSym = false;
        break;
      }
    }
    if (vertSym) {
      solver.transposed = true;
      for (int c = 0; c < n; ++c) {
        std::uint16_t colAllowed = 0U;
        for (int r = 0; r < n; ++r) {
          if (grid[r][c] != 'H') colAllowed |= static_cast<std::uint16_t>(1U << r);
        }
        solver.allowed[c] = colAllowed;
      }
      horizSym = true;
    }
  }

  solver.dfs(full, 0U, 0U, 0U, horizSym ? 0 : -1);
  return results;
}
