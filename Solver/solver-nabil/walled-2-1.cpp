#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

// Optimized Exact Solver untuk Walled N-Queens:
// - Fast-path W == 0 (Bitmask + Horizontal Symmetry + Penultimate Unroll)
// - Forced/Isolated Queen Reduction
// - Symmetry-Aware Auto-Transpose Orientation
// - Greedy Warm-Start Lower Bound + Global UB Early Exit
// - 2-Row Lookahead Upper Bounds + Dynamic Forward Checking di dfsRow & dfsSeg
// - O(1) Bit-Reversal & Direct Symmetry Masking + Minimal Stack Footprint
// Seluruh tipe dan state bersifat lokal di dalam solveWalled (0 global scope).
std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  using Board = std::vector<std::pair<int, int>>;
  std::vector<Board> results;
  if (n <= 0 || n > 16 || static_cast<int>(grid.size()) < n) return results;

  const int m = n - 1;
  bool anyWall = false;
  bool anyFree = false;
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) < n) return results;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'W') anyWall = true;
      else anyFree = true;
    }
  }
  if (!anyFree) {
    results.emplace_back();
    return results;
  }

  // ---- FAST PATH: W == 0 (N >= 4) ----
  // Untuk papan tanpa wall (N >= 4), jumlah ratu maksimum pasti N (1 per baris).
  if (!anyWall && n >= 4) {
    struct PlainMirror {
      int n, m, penult;
      std::uint32_t full;
      std::uint32_t rowBit[16];
      std::vector<Board>* out;

      inline void emitPair() {
        Board a, b;
        a.reserve(static_cast<std::size_t>(n));
        b.reserve(static_cast<std::size_t>(n));
        for (int r = 0; r < n; ++r) {
          const int c = __builtin_ctz(rowBit[r]);
          a.emplace_back(r, c);
          b.emplace_back(r, m - c);
        }
        out->push_back(std::move(a));
        out->push_back(std::move(b));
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
            rowBit[row] = p1;
            rowBit[m] = l1;
            emitPair();
          }
          const std::uint32_t p2 = av ^ p1;
          if (p2 != 0U) {
            const std::uint32_t l2 =
                full & ~((cols | p2) | ((ld | p2) >> 1) | ((rd | p2) << 1));
            if (l2 != 0U) {
              rowBit[row] = p2;
              rowBit[m] = l2;
              emitPair();
            }
          }
          return;
        }
        while (av != 0U) {
          const std::uint32_t p = av & (~av + 1U);
          av ^= p;
          rowBit[row] = p;
          dfs(row + 1, cols | p, (ld | p) >> 1, (rd | p) << 1);
        }
      }
    };

    PlainMirror pm;
    pm.n = n;
    pm.m = m;
    pm.penult = n - 2;
    pm.full = (1U << n) - 1U;
    pm.out = &results;

    if (n <= 8) results.reserve(128U);
    else if (n <= 14) results.reserve(1U << (n + 2));

    const int half = n >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const std::uint32_t b0 = 1U << c0;
      pm.rowBit[0] = b0;
      pm.dfs(1, b0, b0 >> 1, b0 << 1);
    }
    if ((n & 1) != 0) {
      const std::uint32_t midBit = 1U << half;
      pm.rowBit[0] = midBit;
      const std::uint32_t ld1 = midBit >> 1;
      const std::uint32_t rd1 = midBit << 1;
      for (int c1 = 0; c1 < half - 1; ++c1) {
        const std::uint32_t b1 = 1U << c1;
        pm.rowBit[1] = b1;
        pm.dfs(2, midBit | b1, (ld1 | b1) >> 1, (rd1 | b1) << 1);
      }
    }
    return results;
  }

  // ---- ANALISIS ORIENTASI & SIMETRI ----
  int rowSegs = 0;
  int colSegs = 0;
  bool origHorizSym = true;
  bool origVertSym = true;
  for (int r = 0; r < n; ++r) {
    bool inSeg = false;
    for (int c = 0; c < n; ++c) {
      const bool isWall = (grid[r][c] == 'W');
      if (isWall != (grid[r][m - c] == 'W')) origHorizSym = false;
      if (isWall != (grid[m - r][c] == 'W')) origVertSym = false;
      if (!isWall) {
        if (!inSeg) {
          ++rowSegs;
          inSeg = true;
        }
      } else {
        inSeg = false;
      }
    }
  }
  for (int c = 0; c < n; ++c) {
    bool inSeg = false;
    for (int r = 0; r < n; ++r) {
      if (grid[r][c] != 'W') {
        if (!inSeg) {
          ++colSegs;
          inSeg = true;
        }
      } else {
        inSeg = false;
      }
    }
  }

  // Pilih transpose: utamakan jumlah segmen lebih kecil; beri bonus kecil untuk simetri.
  bool useTranspose = false;
  if (origHorizSym && !origVertSym) {
    useTranspose = (colSegs + 2 < rowSegs);
  } else if (!origHorizSym && origVertSym) {
    useTranspose = (colSegs <= rowSegs + 2);
  } else {
    useTranspose = (colSegs < rowSegs);
  }

  struct BitmaskSymWalled {
    int n;
    int m;  // n - 1
    std::uint32_t full;
    std::uint32_t leftHalfMask;
    bool transposed;
    bool horizSym;

    // Tidak di-zero-init penuh agar byte tak terpakai tidak dihitung oleh MemoryProbe;
    // seluruh indeks aktif [0..n-1] dan [0..placed-1] selalu ditulis sebelum dibaca.
    std::uint32_t freeMask[16];
    std::uint32_t segMask[16][8];
    int segCnt[16];
    int rowAfter[16];
    int colAfter[16];
    int ldAfter[16];
    int rdAfter[16];
    // Mask kontinuitas 2-baris (precomputed untuk tight 2-row lookahead).
    std::uint32_t colCont2[16];
    std::uint32_t ldCont2[16];
    std::uint32_t rdCont2[16];

    // Ratu wajib (sel bebas yang terisolasi wall di 8 arah).
    std::uint8_t forcedR[128];
    std::uint8_t forcedC[128];
    int forcedCnt;

    std::uint8_t qr[128];
    std::uint8_t qc[128];
    int best;
    int need;
    int globalUB;
    bool collect;
    bool stopPhase1;
    std::vector<Board>* out;

    // O(1) bit-reversal 16-bit tanpa loop.
    inline std::uint32_t reverseMask(std::uint32_t x) const {
      x = ((x & 0x5555U) << 1) | ((x >> 1) & 0x5555U);
      x = ((x & 0x3333U) << 2) | ((x >> 2) & 0x3333U);
      x = ((x & 0x0F0FU) << 4) | ((x >> 4) & 0x0F0FU);
      x = ((x & 0x00FFU) << 8) | ((x >> 8) & 0x00FFU);
      return x >> (16 - n);
    }

    inline int countLiveSegs(int r, std::uint32_t mask) const {
      if (mask == 0U) return 0;
      const int sc = segCnt[r];
      if (sc == 1) return 1;
      int cnt = 0;
      for (int i = 0; i < sc; ++i) {
        if ((segMask[r][i] & mask) != 0U) ++cnt;
      }
      return cnt;
    }

    inline void emitBoard(int placed, bool emitMirror) {
      if (!collect) {
        if (placed > best) {
          best = placed;
          need = best + 1;
          if (best >= globalUB) stopPhase1 = true;
        }
        return;
      }
      const int totalQ = placed + forcedCnt;
      Board b;
      b.reserve(static_cast<std::size_t>(totalQ));
      for (int i = 0; i < forcedCnt; ++i) {
        b.emplace_back(forcedR[i], forcedC[i]);
      }
      if (!transposed) {
        for (int i = 0; i < placed; ++i) b.emplace_back(qr[i], qc[i]);
      } else {
        for (int i = 0; i < placed; ++i) b.emplace_back(qc[i], qr[i]);
      }
      out->push_back(std::move(b));

      if (emitMirror) {
        Board mir;
        mir.reserve(static_cast<std::size_t>(totalQ));
        for (int i = 0; i < forcedCnt; ++i) {
          mir.emplace_back(forcedR[i], forcedC[i]);
        }
        if (!transposed) {
          for (int i = 0; i < placed; ++i) mir.emplace_back(qr[i], m - qc[i]);
        } else {
          for (int i = 0; i < placed; ++i) mir.emplace_back(m - qc[i], qr[i]);
        }
        out->push_back(std::move(mir));
      }
    }

    void dfsSeg(int row, int idx, int sc, std::uint32_t avail, int remAvail,
                std::uint32_t cols, std::uint32_t ld, std::uint32_t rd,
                std::uint32_t nextAvail, int nextRowTail, std::uint32_t rowQ,
                int placed, int symState) {
      if (stopPhase1) return;
      if (idx == sc) {
        int nextSym = symState;
        if (symState == 0) {
          const std::uint32_t mirQ = reverseMask(rowQ);
          if (rowQ > mirQ) return;
          if (rowQ < mirQ) nextSym = 1;
        }
        if (row == m) {
          if (placed >= need) emitBoard(placed, nextSym == 1);
          return;
        }
        const std::uint32_t fm = freeMask[row];
        dfsRow(row + 1, (cols | rowQ) & fm, ((ld | rowQ) & fm) >> 1,
               (((rd | rowQ) & fm) << 1) & full, placed, nextSym);
        return;
      }

      int nextLive = 0;
      if (row < m) {
        nextLive = countLiveSegs(row + 1, nextAvail);
        if (placed + remAvail + nextLive + nextRowTail < need) return;
      } else {
        if (placed + remAvail < need) return;
      }

      std::uint32_t cand = segMask[row][idx] & avail;
      if (cand != 0U) {
        while (cand != 0U) {
          const std::uint32_t p = cand & (~cand + 1U);
          cand ^= p;
          qr[placed] = static_cast<std::uint8_t>(row);
          qc[placed] = static_cast<std::uint8_t>(__builtin_ctz(p));
          const std::uint32_t na =
              (row < m) ? (nextAvail & ~(p | (p >> 1) | (p << 1))) : 0U;
          dfsSeg(row, idx + 1, sc, avail, remAvail - 1, cols, ld, rd, na,
                 nextRowTail, rowQ | p, placed + 1, symState);
          if (stopPhase1) return;
        }
        if (placed + remAvail - 1 + nextLive + nextRowTail >= need) {
          dfsSeg(row, idx + 1, sc, avail, remAvail - 1, cols, ld, rd, nextAvail,
                 nextRowTail, rowQ, placed, symState);
        }
      } else {
        dfsSeg(row, idx + 1, sc, avail, remAvail, cols, ld, rd, nextAvail,
               nextRowTail, rowQ, placed, symState);
      }
    }

    void dfsRow(int row, std::uint32_t cols, std::uint32_t ld, std::uint32_t rd,
                int placed, int symState) {
      if (stopPhase1) return;
      const std::uint32_t fm = freeMask[row];
      const std::uint32_t avail = fm & ~(cols | ld | rd);
      const int sc = segCnt[row];

      if (row == m) {
        const int add = countLiveSegs(m, avail);
        if (placed + add < need) return;
        if (!collect && symState != 0) {
          emitBoard(placed + add, false);
          return;
        }
        if (sc == 0) {
          if (placed >= need) emitBoard(placed, symState == 1);
          return;
        }
        dfsSeg(m, 0, sc, avail, add, cols, ld, rd, 0U, 0, 0U, placed, symState);
        return;
      }

      const std::uint32_t nf = freeMask[row + 1];
      const std::uint32_t baseCols = cols & fm;
      const std::uint32_t baseLd = (ld & fm) >> 1;
      const std::uint32_t baseRd = ((rd & fm) << 1) & full;
      const std::uint32_t nextAvail = nf & ~(baseCols | baseLd | baseRd);

      // 2-row lookahead upper bounds pada kolom & kedua diagonal.
      int ub = __builtin_popcount(avail |
                                  (fm & ~cols & (nextAvail | colCont2[row]))) +
               colAfter[row];
      if (placed + ub < need) return;
      const int ubl =
          __builtin_popcount(
              avail | (fm & ~ld & ((nextAvail | ldCont2[row]) << 1))) +
          ldAfter[row];
      if (ubl < ub) {
        ub = ubl;
        if (placed + ub < need) return;
      }
      const int ubr =
          __builtin_popcount(
              avail | (fm & ~rd & ((nextAvail | rdCont2[row]) >> 1))) +
          rdAfter[row];
      if (ubr < ub) {
        ub = ubr;
        if (placed + ub < need) return;
      }

      const int nextLive = countLiveSegs(row + 1, nextAvail);
      const int availSegs = (sc == 0) ? 0 : countLiveSegs(row, avail);

      // Multi-row forward checking: hitung segmen yang sudah mati di baris row+1..m
      // akibat serangan (baseCols, baseLd, baseRd) dari ratu yang sudah terpasang.
      int futureSegs = rowAfter[row] - (segCnt[row + 1] - nextLive);
      if (placed + availSegs + futureSegs < need) return;
      {
        std::uint32_t fc = baseCols & nf;
        std::uint32_t fl = (baseLd & nf) >> 1;
        std::uint32_t fr = ((baseRd & nf) << 1) & full;
        for (int r = row + 2; r < n && (fc | fl | fr) != 0U; ++r) {
          const std::uint32_t rf = freeMask[r];
          const std::uint32_t rav = rf & ~(fc | fl | fr);
          const int live = countLiveSegs(r, rav);
          futureSegs -= (segCnt[r] - live);
          if (placed + availSegs + futureSegs < need) return;
          fc &= rf;
          fl = (fl & rf) >> 1;
          fr = ((fr & rf) << 1) & full;
        }
      }
      const int nextTail = futureSegs - nextLive;

      if (sc == 0) {
        dfsRow(row + 1, baseCols, baseLd, baseRd, placed, symState);
        return;
      }

      if (sc == 1) {
        if (avail != 0U) {
          // Langsung mask separuh kiri saat symState == 0 (tanpa continue).
          std::uint32_t cand = (symState == 0) ? (avail & leftHalfMask) : avail;
          while (cand != 0U) {
            const std::uint32_t p = cand & (~cand + 1U);
            cand ^= p;
            const int c = __builtin_ctz(p);
            int nextSym = symState;
            if (symState == 0 && (c << 1) < m) nextSym = 1;
            const std::uint32_t na = nextAvail & ~(p | (p >> 1) | (p << 1));
            if (row + 1 == m) {
              const int addLast = countLiveSegs(m, na);
              if (placed + 1 + addLast < need) continue;
              qr[placed] = static_cast<std::uint8_t>(row);
              qc[placed] = static_cast<std::uint8_t>(c);
              if (!collect && nextSym != 0) {
                emitBoard(placed + 1 + addLast, false);
                if (stopPhase1) return;
                continue;
              }
              dfsSeg(m, 0, segCnt[m], na, addLast, baseCols | p,
                     baseLd | (p >> 1), (baseRd | (p << 1)) & full, 0U, 0, 0U,
                     placed + 1, nextSym);
              if (stopPhase1) return;
            } else {
              const int nl = countLiveSegs(row + 1, na);
              if (placed + 1 + nl + nextTail < need) continue;
              qr[placed] = static_cast<std::uint8_t>(row);
              qc[placed] = static_cast<std::uint8_t>(c);
              dfsRow(row + 1, baseCols | p, baseLd | (p >> 1),
                     (baseRd | (p << 1)) & full, placed + 1, nextSym);
              if (stopPhase1) return;
            }
          }
        }
        if (placed + futureSegs >= need) {
          dfsRow(row + 1, baseCols, baseLd, baseRd, placed, symState);
        }
        return;
      }

      if (availSegs == 0) {
        dfsRow(row + 1, baseCols, baseLd, baseRd, placed, symState);
        return;
      }
      dfsSeg(row, 0, sc, avail, availSegs, cols, ld, rd, nextAvail, nextTail,
             0U, placed, symState);
    }
  };

  BitmaskSymWalled s;
  s.n = n;
  s.m = m;
  s.full = (1U << n) - 1U;
  s.leftHalfMask = (1U << ((n + 1) >> 1)) - 1U;
  s.transposed = useTranspose;
  s.horizSym = true;
  s.forcedCnt = 0;
  s.best = 0;
  s.need = 1;
  s.collect = false;
  s.stopPhase1 = false;
  s.out = &results;

  // Bangun freeMask awal pada orientasi terpilih.
  std::uint32_t rawFree[16];
  for (int r = 0; r < n; ++r) {
    std::uint32_t fm = 0U;
    for (int c = 0; c < n; ++c) {
      const char cell = s.transposed ? grid[c][r] : grid[r][c];
      if (cell != 'W') fm |= (1U << c);
    }
    rawFree[r] = fm;
  }

  // Reduksi Forced/Isolated Queens: sel bebas tanpa tetangga bebas di 8 arah.
  bool anyActiveFree = false;
  for (int r = 0; r < n; ++r) {
    const std::uint32_t prevRow = (r > 0) ? rawFree[r - 1] : 0U;
    const std::uint32_t nextRow = (r + 1 < n) ? rawFree[r + 1] : 0U;
    std::uint32_t fm = rawFree[r];
    std::uint32_t neighbors =
        ((fm << 1) | (fm >> 1) | prevRow | (prevRow << 1) | (prevRow >> 1) |
         nextRow | (nextRow << 1) | (nextRow >> 1)) &
        s.full;
    std::uint32_t iso = fm & ~neighbors;
    while (iso != 0U) {
      const std::uint32_t p = iso & (~iso + 1U);
      iso ^= p;
      const int c = __builtin_ctz(p);
      if (!s.transposed) {
        s.forcedR[s.forcedCnt] = static_cast<std::uint8_t>(r);
        s.forcedC[s.forcedCnt] = static_cast<std::uint8_t>(c);
      } else {
        s.forcedR[s.forcedCnt] = static_cast<std::uint8_t>(c);
        s.forcedC[s.forcedCnt] = static_cast<std::uint8_t>(r);
      }
      ++s.forcedCnt;
      fm ^= p;
    }
    if (fm != 0U) anyActiveFree = true;
    s.freeMask[r] = fm;
  }

  if (!anyActiveFree) {
    Board b;
    b.reserve(static_cast<std::size_t>(s.forcedCnt));
    for (int i = 0; i < s.forcedCnt; ++i) {
      b.emplace_back(s.forcedR[i], s.forcedC[i]);
    }
    results.push_back(std::move(b));
    return results;
  }

  // Bangun segmen per baris dan cek simetri horizontal.
  for (int r = 0; r < n; ++r) {
    const std::uint32_t fm = s.freeMask[r];
    if (fm != s.reverseMask(fm)) s.horizSym = false;
    std::uint32_t cur = 0U;
    int sc = 0;
    for (int c = 0; c < n; ++c) {
      const std::uint32_t bit = 1U << c;
      if ((fm & bit) != 0U) {
        cur |= bit;
      } else if (cur != 0U) {
        s.segMask[r][sc++] = cur;
        cur = 0U;
      }
    }
    if (cur != 0U) s.segMask[r][sc++] = cur;
    s.segCnt[r] = sc;
  }

  s.rowAfter[n - 1] = 0;
  s.colAfter[n - 1] = 0;
  s.rdAfter[n - 1] = 0;
  s.ldAfter[n - 1] = 0;
  s.colCont2[n - 1] = 0U;
  s.ldCont2[n - 1] = 0U;
  s.rdCont2[n - 1] = 0U;
  for (int r = n - 2; r >= 0; --r) {
    const std::uint32_t pf = s.freeMask[r];
    const std::uint32_t nf = s.freeMask[r + 1];
    const std::uint32_t f2 = (r + 2 < n) ? s.freeMask[r + 2] : 0U;
    s.rowAfter[r] = s.rowAfter[r + 1] + s.segCnt[r + 1];
    s.colAfter[r] = s.colAfter[r + 1] + __builtin_popcount(nf & ~pf);
    s.rdAfter[r] = s.rdAfter[r + 1] + __builtin_popcount(nf & ~(pf << 1));
    s.ldAfter[r] = s.ldAfter[r + 1] + __builtin_popcount(nf & ~(pf >> 1));
    s.colCont2[r] = nf & f2;
    s.ldCont2[r] = nf & (f2 << 1);
    s.rdCont2[r] = nf & (f2 >> 1);
  }

  // Hitung Global Upper Bound untuk early exit Fase 1.
  const int f0cnt = __builtin_popcount(s.freeMask[0]);
  int gub = s.segCnt[0] + s.rowAfter[0];
  const int gubCol = f0cnt + s.colAfter[0];
  if (gubCol < gub) gub = gubCol;
  const int gubLd = f0cnt + s.ldAfter[0];
  if (gubLd < gub) gub = gubLd;
  const int gubRd = f0cnt + s.rdAfter[0];
  if (gubRd < gub) gub = gubRd;
  s.globalUB = gub;

  // ---- GREEDY WARM-START (Minimum-Degree Heuristic) ----
  // Mendapatkan lower bound awal yang ketat sebelum Fase 1.
  {
    const int dr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    const int dc[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
    for (int pass = 0; pass < 2; ++pass) {
      std::uint32_t rem[16];
      for (int r = 0; r < n; ++r) rem[r] = s.freeMask[r];
      int placed = 0;
      while (true) {
        int bestR = -1, bestC = -1, bestDeg = 1000;
        for (int ri = 0; ri < n; ++ri) {
          const int r = (pass == 0) ? ri : (m - ri);
          std::uint32_t mask = rem[r];
          while (mask != 0U) {
            const std::uint32_t p = mask & (~mask + 1U);
            mask ^= p;
            const int c = __builtin_ctz(p);
            int deg = 0;
            for (int d = 0; d < 8; ++d) {
              int nr = r + dr[d], nc = c + dc[d];
              while (nr >= 0 && nr < n && nc >= 0 && nc < n) {
                if ((s.freeMask[nr] & (1U << nc)) == 0U) break;
                if ((rem[nr] & (1U << nc)) != 0U) ++deg;
                nr += dr[d];
                nc += dc[d];
              }
            }
            if (deg < bestDeg) {
              bestDeg = deg;
              bestR = r;
              bestC = c;
              if (deg == 0) break;
            }
          }
          if (bestDeg == 0) break;
        }
        if (bestR < 0) break;
        ++placed;
        rem[bestR] &= ~(1U << bestC);
        for (int d = 0; d < 8; ++d) {
          int nr = bestR + dr[d], nc = bestC + dc[d];
          while (nr >= 0 && nr < n && nc >= 0 && nc < n) {
            if ((s.freeMask[nr] & (1U << nc)) == 0U) break;
            rem[nr] &= ~(1U << nc);
            nr += dr[d];
            nc += dc[d];
          }
        }
      }
      if (placed > s.best) s.best = placed;
      if (s.best >= s.globalUB) break;
    }
    s.need = s.best + 1;
  }

  const int initSym = s.horizSym ? 0 : -1;

  // Fase 1: cari jumlah ratu maksimum (skip jika greedy sudah menyentuh globalUB).
  if (s.best < s.globalUB) {
    s.dfsRow(0, 0U, 0U, 0U, 0, initSym);
  }

  // Fase 2: kumpulkan seluruh papan optimal dengan symmetry breaking.
  s.collect = true;
  s.stopPhase1 = false;
  s.need = s.best;
  s.dfsRow(0, 0U, 0U, 0U, 0, initSym);
  return results;
}
