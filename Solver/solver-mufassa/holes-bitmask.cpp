#include <string>
#include <vector>

#include "nqueens.h"

namespace {

struct Search {
  int n;
  unsigned full;
  int cols[16];
  unsigned hole[16];
  std::vector<std::vector<int>>* out;

  void go(int row, unsigned c, unsigned ld, unsigned rd) {
    if (row == n) {
      out->emplace_back(cols, cols + n);
      return;
    }
    unsigned avail = full & ~(c | ld | rd | hole[row]);
    while (avail) {
      unsigned bit = avail & (~avail + 1);
      avail ^= bit;
      cols[row] = __builtin_ctz(bit);
      go(row + 1, c | bit, ((ld | bit) << 1) & full, (rd | bit) >> 1);
    }
  }
};

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> res;
  if (n <= 0 || n > 16) return res;
  Search s;
  s.n = n;
  s.full = (1u << n) - 1;
  s.out = &res;
  for (int r = 0; r < n; ++r) {
    unsigned m = 0;
    for (int c = 0; c < n; ++c)
      if (grid[r][c] == 'H') m |= 1u << c;
    if (m == s.full) return res;  
    s.hole[r] = m;
  }
  s.go(0, 0, 0, 0);
  return res;
}
