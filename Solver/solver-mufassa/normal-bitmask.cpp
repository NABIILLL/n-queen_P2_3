#include <vector>

#include "nqueens.h"

namespace {

struct Search {
  int n;
  unsigned full;
  int cols[16];
  std::vector<std::vector<int>>* out;

  void go(int row, unsigned c, unsigned ld, unsigned rd, bool mirror) {
    if (row == n) {
      out->emplace_back(cols, cols + n);
      if (mirror) {
        std::vector<int> m(n);
        for (int i = 0; i < n; ++i) m[i] = n - 1 - cols[i];
        out->push_back(std::move(m));
      }
      return;
    }
    unsigned avail = full & ~(c | ld | rd);
    while (avail) {
      unsigned bit = avail & (~avail + 1);
      avail ^= bit;
      cols[row] = __builtin_ctz(bit);
      go(row + 1, c | bit, ((ld | bit) << 1) & full, (rd | bit) >> 1, mirror);
    }
  }
};

} 

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> res;
  if (n <= 0 || n > 16) return res;
  Search s;
  s.n = n;
  s.full = (1u << n) - 1;
  s.out = &res;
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
