// Solver Normal N-Queens (v7):
// - Single compact dfs() agar V8 JIT langsung mengoptimasi sejak warm-up:
//   Dihedral D4 (8x) + Border Masking + Early Transpose Pruning (c1 = 2..m-1)
//   + Forced-Edge (bound2 - 1 / bound2) & allowLast Exhaustion Pruning
//   + Forced last-row col (m-1) saat d=1 & b1=m + Penultimate Unroll (n-2).
// - Space-minimal (seperti walled-3): 0 global scope, compact uint8_t/uint16_t state
//   (tanpa rowBit[16]/tmp[16]), noinline emit in-place + restore, dan exact reserve.
#include <cstdint>
#include <vector>

#include "nqueens.h"

namespace {

inline void pushMirrorPair(std::vector<std::vector<int>>& out, std::uint8_t* src,
                           int n, int m) {
  out.emplace_back(src, src + n);
  for (int r = 0; r < n; ++r) src[r] = static_cast<std::uint8_t>(m - src[r]);
  out.emplace_back(src, src + n);
  for (int r = 0; r < n; ++r) src[r] = static_cast<std::uint8_t>(m - src[r]);
}

inline void pushFour(std::vector<std::vector<int>>& out, std::uint8_t* src,
                     int n, int m, bool restore) {
  out.emplace_back(src, src + n);
  for (int r = 0; r < n; ++r) src[r] = static_cast<std::uint8_t>(m - src[r]);
  out.emplace_back(src, src + n);
  for (int l = 0, r = m; l < r; ++l, --r) {
    const std::uint8_t t = src[l];
    src[l] = src[r];
    src[r] = t;
  }
  out.emplace_back(src, src + n);
  for (int r = 0; r < n; ++r) src[r] = static_cast<std::uint8_t>(m - src[r]);
  out.emplace_back(src, src + n);
  if (restore) {
    for (int l = 0, r = m; l < r; ++l, --r) {
      const std::uint8_t t = src[l];
      src[l] = src[r];
      src[r] = t;
    }
  }
}

inline int cmpT(const std::uint8_t* b, const std::uint8_t* src, int n, int m,
                bool flipV, bool flipH) {
  for (int r = 1; r < n; ++r) {
    const int c = src[flipV ? (m - r) : r];
    const int v = flipH ? (m - c) : c;
    if (v != b[r]) return v - b[r];
  }
  return 0;
}

// noinline menjaga fungsi hot dfs() tetap ringkas bagi compiler WASM.
__attribute__((noinline)) void emit(std::vector<std::vector<int>>& out,
                                    std::uint8_t* b, int n, int d) {
  const int m = n - 1;
  std::uint8_t tr[16];
  for (int r = 0; r < n; ++r) tr[b[r]] = static_cast<std::uint8_t>(r);

  if (d == 0) {
    pushFour(out, b, n, m, true);
    pushFour(out, tr, n, m, false);
    return;
  }
  const int md = m - d;
  const int bm = b[m], t0 = tr[0], tm = tr[m];
  if (bm != d && bm != md && t0 != d && t0 != md && tm != d && tm != md) {
    pushFour(out, b, n, m, true);
    pushFour(out, tr, n, m, false);
    return;
  }
  if (bm == d && cmpT(b, b, n, m, true, false) < 0) return;
  int c3 = 1;
  if (bm == md) {
    c3 = cmpT(b, b, n, m, true, true);
    if (c3 < 0) return;
  }
  if (t0 == d && cmpT(b, tr, n, m, false, false) < 0) return;
  int c5 = 1;
  if (t0 == md) {
    c5 = cmpT(b, tr, n, m, false, true);
    if (c5 < 0) return;
  }
  if (tm == d && cmpT(b, tr, n, m, true, false) < 0) return;
  if (tm == md && cmpT(b, tr, n, m, true, true) < 0) return;

  if (c5 == 0) {
    pushMirrorPair(out, b, n, m);
  } else if (c3 == 0) {
    pushMirrorPair(out, b, n, m);
    pushMirrorPair(out, tr, n, m);
  } else {
    pushFour(out, b, n, m, true);
    pushFour(out, tr, n, m, false);
  }
}

struct CompactD4B {
  std::uint8_t n, m, penult, d, bound2, minExh;
  std::uint16_t edges, allowLast;
  std::uint16_t rowAllow[16];
  std::uint8_t b[16];
  std::vector<std::vector<int>>* out;

  void dfs(int row, std::uint32_t cols, std::uint32_t ld, std::uint32_t rd,
           std::uint32_t avail) {
    if (row == penult) {
      const std::uint32_t lastAllow = rowAllow[m];
      const std::uint32_t b1 = avail & (~avail + 1U);
      const std::uint32_t l1 =
          lastAllow & ~((cols | b1) | ((ld | b1) >> 1) | ((rd | b1) << 1));
      if (l1 != 0U) {
        b[row] = static_cast<std::uint8_t>(__builtin_ctz(b1));
        b[m] = static_cast<std::uint8_t>(__builtin_ctz(l1));
        emit(*out, b, n, d);
      }
      const std::uint32_t b2 = avail ^ b1;
      if (b2 != 0U) {
        const std::uint32_t l2 =
            lastAllow & ~((cols | b2) | ((ld | b2) >> 1) | ((rd | b2) << 1));
        if (l2 != 0U) {
          b[row] = static_cast<std::uint8_t>(__builtin_ctz(b2));
          b[m] = static_cast<std::uint8_t>(__builtin_ctz(l2));
          emit(*out, b, n, d);
        }
      }
      return;
    }
    const int nxt = row + 1;
    const std::uint32_t nextAllow = rowAllow[nxt];
    const bool checkExh = (nxt >= minExh);
    const bool checkEdge = (nxt == bound2 - 1 || nxt == bound2);
    do {
      const std::uint32_t bit = avail & (~avail + 1U);
      avail ^= bit;
      const std::uint32_t nc = cols | bit;
      if (checkExh && (allowLast & ~nc) == 0U) continue;
      const std::uint32_t nl = (ld | bit) >> 1;
      const std::uint32_t nr = (rd | bit) << 1;
      std::uint32_t nav = nextAllow & ~(nc | nl | nr);
      if (nav == 0U) continue;
      if (checkEdge) {
        if (nxt == bound2 - 1) {
          if ((nc & edges) == 0U) {
            nav &= edges;
            if (nav == 0U) continue;
          }
        } else {
          const std::uint32_t need = edges & ~nc;
          if (need == edges) continue;
          if (need != 0U) {
            nav &= need;
            if (nav == 0U) continue;
          }
        }
      }
      b[row] = static_cast<std::uint8_t>(__builtin_ctz(bit));
      dfs(nxt, nc, nl, nr, nav);
    } while (avail != 0U);
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> results;
  if (n <= 0 || n > 16) return results;
  if (n == 1) {
    results.push_back({0});
    return results;
  }
  if (n <= 3) return results;

  // Pakai if/else if agar tidak menghasilkan jump table statis (.rodata).
  if (n <= 6) results.reserve(10U);
  else if (n == 7) results.reserve(40U);
  else if (n == 8) results.reserve(92U);
  else if (n == 9) results.reserve(352U);
  else if (n == 10) results.reserve(724U);
  else if (n == 11) results.reserve(2680U);
  else if (n == 12) results.reserve(14200U);
  else if (n == 13) results.reserve(73712U);

  const std::uint32_t fullMask = (1U << n) - 1U;
  CompactD4B s;
  s.n = static_cast<std::uint8_t>(n);
  s.m = static_cast<std::uint8_t>(n - 1);
  s.penult = static_cast<std::uint8_t>(n - 2);
  s.edges = static_cast<std::uint16_t>(1U | (1U << s.m));
  s.out = &results;

  // Kasus 1: Ratu di sudut (0, 0) + Early Transpose Pruning (c1 = 2..m-1).
  s.d = 0;
  s.bound2 = 30;
  s.minExh = 30;
  s.allowLast = static_cast<std::uint16_t>(fullMask);
  s.b[0] = 0;
  for (int r = 2; r < n; ++r) s.rowAllow[r] = static_cast<std::uint16_t>(fullMask);
  const std::uint16_t noCol1 = static_cast<std::uint16_t>(fullMask & ~2U);
  for (int c1 = 2; c1 < s.m; ++c1) {
    if (c1 > 2) s.rowAllow[c1 - 1] = noCol1;
    const std::uint32_t b1 = 1U << c1;
    s.b[1] = static_cast<std::uint8_t>(c1);
    const std::uint32_t c2 = 1U | b1, l2 = b1 >> 1, r2 = (2U | b1) << 1;
    const std::uint32_t av2 = s.rowAllow[2] & ~(c2 | l2 | r2);
    if (av2 != 0U) s.dfs(2, c2, l2, r2, av2);
  }

  // Kasus 2: Ratu di sisi (0, d) untuk 1 <= d < n/2 dengan Border Masking.
  const std::uint32_t innerCols = fullMask & ~static_cast<std::uint32_t>(s.edges);
  const int half = n >> 1;
  for (int d = 1; d < half; ++d) {
    s.d = static_cast<std::uint8_t>(d);
    s.bound2 = static_cast<std::uint8_t>(s.m - d);
    s.minExh = static_cast<std::uint8_t>(n - 2 * d);
    for (int r = 1; r < s.m; ++r) {
      s.rowAllow[r] = static_cast<std::uint16_t>(
          (r < d || r > s.bound2) ? innerCols : fullMask);
    }
    const std::uint16_t baseLast =
        static_cast<std::uint16_t>(((1U << (n - 2 * d)) - 1U) << d);
    s.allowLast = baseLast;
    s.rowAllow[s.m] = baseLast;
    const std::uint32_t b0 = 1U << d;
    s.b[0] = static_cast<std::uint8_t>(d);
    std::uint32_t av1 = s.rowAllow[1] & ~(b0 | (b0 >> 1) | (b0 << 1));
    if (d == 1 && n >= 5) {
      while (av1 != 0U) {
        const std::uint32_t b1 = av1 & (~av1 + 1U);
        av1 ^= b1;
        s.b[1] = static_cast<std::uint8_t>(__builtin_ctz(b1));
        const std::uint16_t al = (b1 == (1U << s.m))
                                     ? static_cast<std::uint16_t>(1U << (s.m - 1))
                                     : baseLast;
        s.allowLast = al;
        s.rowAllow[s.m] = al;
        const std::uint32_t c2 = b0 | b1;
        const std::uint32_t l2 = ((b0 >> 1) | b1) >> 1;
        const std::uint32_t r2 = ((b0 << 1) | b1) << 1;
        const std::uint32_t av2 = s.rowAllow[2] & ~(c2 | l2 | r2);
        if (av2 != 0U) s.dfs(2, c2, l2, r2, av2);
      }
    } else if (av1 != 0U) {
      if (1 == s.bound2 - 1) av1 &= s.edges;
      if (av1 != 0U) s.dfs(1, b0, b0 >> 1, b0 << 1, av1);
    }
  }

  return results;
}
