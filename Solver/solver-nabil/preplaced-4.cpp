#include <cstdint>
#include <utility>
#include <vector>

#include "nqueens.h"

// Exact Solver Pre-placed N-Queens:
// Fixed Queen Validation -> 32-bit Global Bitmask (cols, d1, d2) ->
// Iterative Dynamic MRV + Forward Checking + Unit Propagation (Naked & Hidden Singles)
// + Safe Symmetry Breaking (P == 0 fast-path & center-column symmetry).
// 0 global/static scope, minimal stack & lazy anti-reallocation heap.
std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n > 16) return results;

  const int m = n - 1;
  const std::uint32_t full = (1U << n) - 1U;

  // Step 1 & 2: Validasi O(P) + Inisialisasi Bitmask Global (tanpa tabel stat[32]).
  int board[16];
  std::uint32_t rowSeen = 0U;
  std::uint32_t curCols = 0U;
  std::uint32_t curD1 = 0U;  // r + c
  std::uint32_t curD2 = 0U;  // (n - 1 - r) + c
  bool horizSym = true;

  for (std::size_t i = 0; i < preplaced.size(); ++i) {
    const int r = preplaced[i].first;
    const int c = preplaced[i].second;
    if (r < 0 || r >= n || c < 0 || c >= n) return results;
    const std::uint32_t rb = 1U << r;
    const std::uint32_t cb = 1U << c;
    const std::uint32_t b1 = 1U << (r + c);
    const std::uint32_t b2 = 1U << (m - r + c);
    if ((rowSeen & rb) || (curCols & cb) || (curD1 & b1) || (curD2 & b2)) {
      return results;  // Konflik antar preplaced queen.
    }
    rowSeen |= rb;
    curCols |= cb;
    curD1 |= b1;
    curD2 |= b2;
    board[r] = c;
    if ((c << 1) != m) horizSym = false;
  }

  std::uint32_t curRem = full ^ rowSeen;
  if (curRem == 0U) {
    results.emplace_back(board, board + n);
    return results;
  }

  // Batas atas kapasitas vector luar (hanya di-reserve saat solusi pertama ditemukan).
  std::size_t maxCap = 0U;
  if (n <= 6) maxCap = 16U;
  else if (n == 7) maxCap = 64U;
  else if (n == 8) maxCap = 128U;
  else if (n == 9) maxCap = 512U;
  else if (n == 10) maxCap = 1024U;
  else if (n == 11) maxCap = 4096U;
  else if (n == 12) maxCap = 16384U;

  // ---- FAST PATH: P == 0 (N >= 4) ----
  if (preplaced.empty() && n >= 4) {
    struct PlainMirrorPre {
      int n, m, penult;
      std::uint32_t full;
      std::size_t maxCap;
      int tmp[16];
      std::uint8_t colOf[16];
      std::vector<std::vector<int>>* out;

      inline void emitPair() {
        if (out->empty() && maxCap != 0U) out->reserve(maxCap);
        for (int r = 0; r < n; ++r) tmp[r] = colOf[r];
        out->emplace_back(tmp, tmp + n);
        for (int r = 0; r < n; ++r) tmp[r] = m - colOf[r];
        out->emplace_back(tmp, tmp + n);
      }

      void dfs(int row, std::uint32_t cols, std::uint32_t ld,
               std::uint32_t rd) {
        std::uint32_t av = full & ~(cols | ld | rd);
        if (row == penult) {
          if (av == 0U) return;
          const std::uint32_t p1 = av & (~av + 1U);
          const std::uint32_t l1 =
              full & ~((cols | p1) | ((ld | p1) >> 1) | ((rd | p1) << 1));
          if (l1 != 0U) {
            colOf[row] = static_cast<std::uint8_t>(__builtin_ctz(p1));
            colOf[m] = static_cast<std::uint8_t>(__builtin_ctz(l1));
            emitPair();
          }
          const std::uint32_t p2 = av ^ p1;
          if (p2 != 0U) {
            const std::uint32_t l2 =
                full & ~((cols | p2) | ((ld | p2) >> 1) | ((rd | p2) << 1));
            if (l2 != 0U) {
              colOf[row] = static_cast<std::uint8_t>(__builtin_ctz(p2));
              colOf[m] = static_cast<std::uint8_t>(__builtin_ctz(l2));
              emitPair();
            }
          }
          return;
        }
        while (av != 0U) {
          const std::uint32_t p = av & (~av + 1U);
          av ^= p;
          colOf[row] = static_cast<std::uint8_t>(__builtin_ctz(p));
          dfs(row + 1, cols | p, (ld | p) >> 1, (rd | p) << 1);
        }
      }
    };

    PlainMirrorPre pm;
    pm.n = n;
    pm.m = m;
    pm.penult = n - 2;
    pm.full = full;
    pm.maxCap = maxCap;
    pm.out = &results;

    const int half = n >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const std::uint32_t b0 = 1U << c0;
      pm.colOf[0] = static_cast<std::uint8_t>(c0);
      pm.dfs(1, b0, b0 >> 1, b0 << 1);
    }
    if ((n & 1) != 0) {
      const std::uint32_t midBit = 1U << half;
      pm.colOf[0] = static_cast<std::uint8_t>(half);
      const std::uint32_t ld1 = midBit >> 1;
      const std::uint32_t rd1 = midBit << 1;
      for (int c1 = 0; c1 < half - 1; ++c1) {
        const std::uint32_t b1 = 1U << c1;
        pm.colOf[1] = static_cast<std::uint8_t>(c1);
        pm.dfs(2, midBit | b1, (ld1 | b1) >> 1, (rd1 | b1) << 1);
      }
    }
    return results;
  }

  // ---- GENERAL PATH: P >= 1 (atau N < 4) ----
  // Iterative Dynamic MRV + Forward Checking + Unit Propagation (Naked & Hidden Singles).
  const std::uint32_t leftHalfMask = (1U << ((n + 1) >> 1)) - 1U;

  std::uint16_t stRem[16];
  std::uint16_t stCols[16];
  std::uint32_t stD1[16];
  std::uint32_t stD2[16];
  std::uint16_t stCand[16];
  std::uint8_t stRow[16];
  std::int8_t stSym[16];
  int tmp[16];

  auto emitSol = [&](bool emitMirror) {
    if (results.empty() && maxCap != 0U) results.reserve(maxCap);
    results.emplace_back(board, board + n);
    if (emitMirror) {
      for (int r = 0; r < n; ++r) tmp[r] = m - board[r];
      results.emplace_back(tmp, tmp + n);
    }
  };

  int top = 0;
  int curSym = horizSym ? 0 : -1;

  while (true) {
    bool dead = false;
    int bestRow = -1;
    std::uint32_t bestAv = 0U;

    // Step 3: Forward Checking + Constraint Propagation (Naked & Hidden Singles).
    while (curRem != 0U) {
      std::uint32_t scan = curRem;
      std::uint32_t once = 0U;
      std::uint32_t twice = 0U;
      bestRow = -1;
      bestAv = 0U;
      int bestCnt = 100;
      bool propagated = false;

      while (scan != 0U) {
        const std::uint32_t rBit = scan & (~scan + 1U);
        scan ^= rBit;
        const int r = __builtin_ctz(rBit);
        const std::uint32_t av =
            full & ~(curCols | (curD1 >> r) | (curD2 >> (m - r)));

        if (av == 0U) {
          dead = true;
          break;
        }
        if ((av & (av - 1U)) == 0U) {
          // Naked Single: hanya 1 kolom legal pada baris r -> langsung pasang.
          board[r] = __builtin_ctz(av);
          curRem ^= rBit;
          curCols |= av;
          curD1 |= (av << r);
          curD2 |= (av << (m - r));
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

      if (dead) break;
      if (propagated) continue;

      // Column-Union Forward Check: setiap kolom tersisa harus punya minimal 1 baris.
      if (once != (full & ~curCols)) {
        dead = true;
        break;
      }

      // Hidden Single pada kolom (hanya saat curSym != 0 agar simetri aman).
      if (curSym != 0) {
        const std::uint32_t uniqueCols = once & ~twice;
        if (uniqueCols != 0U) {
          const std::uint32_t uc = uniqueCols & (~uniqueCols + 1U);
          std::uint32_t findScan = curRem;
          while (findScan != 0U) {
            const std::uint32_t rBit = findScan & (~findScan + 1U);
            findScan ^= rBit;
            const int r = __builtin_ctz(rBit);
            const std::uint32_t av =
                full & ~(curCols | (curD1 >> r) | (curD2 >> (m - r)));
            if ((av & uc) != 0U) {
              board[r] = __builtin_ctz(uc);
              curRem ^= rBit;
              curCols |= uc;
              curD1 |= (uc << r);
              curD2 |= (uc << (m - r));
              propagated = true;
              break;
            }
          }
          if (propagated) continue;
        }
      }
      break;
    }

    if (!dead && curRem == 0U) {
      emitSol(curSym == 1);
      dead = true;
    }

    // Step 4: Branching pada baris MRV (bestRow).
    if (!dead) {
      std::uint32_t cand = (curSym == 0) ? (bestAv & leftHalfMask) : bestAv;
      const std::uint32_t p = cand & (~cand + 1U);
      cand ^= p;
      const std::uint32_t nextRem = curRem ^ (1U << bestRow);

      if (cand != 0U) {
        stRem[top] = static_cast<std::uint16_t>(nextRem);
        stCols[top] = static_cast<std::uint16_t>(curCols);
        stD1[top] = curD1;
        stD2[top] = curD2;
        stCand[top] = static_cast<std::uint16_t>(cand);
        stRow[top] = static_cast<std::uint8_t>(bestRow);
        stSym[top] = static_cast<std::int8_t>(curSym);
        ++top;
      }

      const int c = __builtin_ctz(p);
      board[bestRow] = c;
      if (curSym == 0 && (c << 1) < m) curSym = 1;
      curRem = nextRem;
      curCols |= p;
      curD1 |= (p << bestRow);
      curD2 |= (p << (m - bestRow));
      continue;
    }

    // Backtrack iteratif.
    if (top == 0) break;
    const int idx = top - 1;
    std::uint32_t cand = stCand[idx];
    const std::uint32_t p = cand & (~cand + 1U);
    cand ^= p;

    const int r = stRow[idx];
    curRem = stRem[idx];
    curCols = stCols[idx];
    curD1 = stD1[idx];
    curD2 = stD2[idx];
    curSym = stSym[idx];

    if (cand != 0U) {
      stCand[idx] = static_cast<std::uint16_t>(cand);
    } else {
      --top;
    }

    const int c = __builtin_ctz(p);
    board[r] = c;
    if (curSym == 0 && (c << 1) < m) curSym = 1;
    curCols |= p;
    curD1 |= (p << r);
    curD2 |= (p << (m - r));
  }

  return results;  // NRVO
}
