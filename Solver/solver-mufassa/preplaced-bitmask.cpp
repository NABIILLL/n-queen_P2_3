#include <cstdlib>
#include <vector>

#include "nqueens.h"

namespace {

struct Search {
  int n;
  unsigned full;
  int cols[16];
  int fixedCol[16];
  unsigned forbid[16];
  std::vector<std::vector<int>>* out;

  void go(int row, unsigned c, unsigned ld, unsigned rd, bool mirror) {
    while (row < n && fixedCol[row] >= 0) {
      cols[row] = fixedCol[row];
      ++row;
      ld = (ld << 1) & full;
      rd >>= 1;
    }
    if (row == n) {
      out->emplace_back(cols, cols + n);
      if (mirror) {
        std::vector<int> m(n);
        for (int i = 0; i < n; ++i) m[i] = n - 1 - cols[i];
        out->push_back(std::move(m));
      }
      return;
    }
    unsigned avail = full & ~(c | ld | rd | forbid[row]);
    while (avail) {
      unsigned bit = avail & (~avail + 1);
      avail ^= bit;
      cols[row] = __builtin_ctz(bit);
      go(row + 1, c | bit, ((ld | bit) << 1) & full, (rd | bit) >> 1, mirror);
    }
  }
};

} 

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> res;
  if (n <= 0 || n > 16) return res;
  Search s;
  s.n = n;
  s.full = (1u << n) - 1;
  s.out = &res;
  for (int i = 0; i < n; ++i) {
    s.fixedCol[i] = -1;
    s.forbid[i] = 0;
  }
  const int p = static_cast<int>(preplaced.size());
  for (int i = 0; i < p; ++i) {
    const int r = preplaced[i].first, c = preplaced[i].second;
    if (r < 0 || r >= n || c < 0 || c >= n) return res;
    for (int j = i + 1; j < p; ++j) {
      const int dr = r - preplaced[j].first, dc = c - preplaced[j].second;
      if (dr == 0 || dc == 0 || std::abs(dr) == std::abs(dc)) return res;  // dua ratu preplaced saling serang
    }
    s.fixedCol[r] = c;
  }
  for (int r = 0; r < n; ++r) {
    if (s.fixedCol[r] >= 0) continue;
    unsigned f = 0;
    for (int i = 0; i < p; ++i) {
      const int d = r - preplaced[i].first, c = preplaced[i].second;
      f |= 1u << c;
      if (c + d >= 0 && c + d < n) f |= 1u << (c + d);
      if (c - d >= 0 && c - d < n) f |= 1u << (c - d);
    }
    s.forbid[r] = f;
  }

  if (p == 0) {  // sama dengan Normal: pakai simetri
    const int half = n / 2;
    for (int c = 0; c < half; ++c) {
      unsigned bit = 1u << c;
      s.cols[0] = c;
      s.go(1, bit, (bit << 1) & s.full, bit >> 1, true);
    }
    if (n & 1) {
      unsigned bit = 1u << half;
      s.cols[0] = half;
      s.go(1, bit, (bit << 1) & s.full, bit >> 1, false);
    }
    return res;
  }
  s.go(0, 0, 0, 0, false);
  return res;
}
