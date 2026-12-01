#include <cstdint>
#include <vector>

#include "nqueens.h"

namespace {

const int MAX_N = 31;

// Bitmask Backtracking + Reduksi Simetri Dihedral D4 (rotasi & refleksi)
// + Boundary Pruning + Flat Buffer untuk meminimalkan realokasi heap.
struct NormalSolver {
  int n;
  int last_row;
  std::uint32_t full_mask;
  std::uint32_t row_allow[MAX_N] = {};
  int board[MAX_N] = {};
  std::vector<std::uint8_t> flat;

  explicit NormalSolver(int size)
      : n(size), last_row(size - 1), full_mask((1U << size) - 1U) {}

  inline void pushFlat(const int* sol) {
    const size_t old_size = flat.size();
    flat.resize(old_size + static_cast<size_t>(n));
    std::uint8_t* dst = flat.data() + old_size;
    for (int r = 0; r < n; ++r) {
      dst[r] = static_cast<std::uint8_t>(sol[r]);
    }
  }

  inline int cmpBoard(const int* a, const int* b) const {
    for (int r = 0; r < n; ++r) {
      if (a[r] != b[r]) return a[r] < b[r] ? -1 : 1;
    }
    return 0;
  }

  void emitOrbitCorner() {
    const int m = last_row;
    int t4[MAX_N];
    for (int r = 0; r < n; ++r) t4[board[r]] = r;

    const int cmp = cmpBoard(t4, board);
    if (cmp < 0) return;  // Bukan representatif kanonik (sudah dicetak saat t4)

    int tmp[MAX_N];
    // t0: identitas
    pushFlat(board);
    // t1: cermin horizontal (r, m - c)
    for (int r = 0; r < n; ++r) tmp[r] = m - board[r];
    pushFlat(tmp);
    // t2: cermin vertikal (m - r, c)
    for (int r = 0; r < n; ++r) tmp[r] = board[m - r];
    pushFlat(tmp);
    // t3: rotasi 180 (m - r, m - c)
    for (int r = 0; r < n; ++r) tmp[r] = m - board[m - r];
    pushFlat(tmp);

    if (cmp > 0) {
      // t4: transpose (c, r)
      pushFlat(t4);
      // t5: rotasi 90 (c, m - r)
      for (int r = 0; r < n; ++r) tmp[r] = m - t4[r];
      pushFlat(tmp);
      // t6: rotasi 270 (m - c, r)
      for (int r = 0; r < n; ++r) tmp[r] = t4[m - r];
      pushFlat(tmp);
      // t7: anti-transpose (m - c, m - r)
      for (int r = 0; r < n; ++r) tmp[r] = m - t4[m - r];
      pushFlat(tmp);
    }
  }

  void emitOrbitGeneral(int d) {
    const int m = last_row;
    int t[8][MAX_N];
    for (int r = 0; r < n; ++r) {
      const int c = board[r];
      t[0][r] = c;
      t[1][r] = m - c;
      t[2][m - r] = c;
      t[3][m - r] = m - c;
      t[4][c] = r;
      t[5][c] = m - r;
      t[6][m - c] = r;
      t[7][m - c] = m - r;
    }

    // Pastikan t[0] adalah representatif terkecil secara leksikografis di orbit D4-nya.
    for (int k = 1; k < 8; ++k) {
      if (t[k][0] > d) continue;
      if (t[k][0] < d || cmpBoard(t[k], t[0]) < 0) return;
    }

    // Simpan semua orientasi unik di orbit D4 (2, 4, atau 8 solusi).
    for (int k = 0; k < 8; ++k) {
      bool dup = false;
      for (int j = 0; j < k; ++j) {
        if (cmpBoard(t[k], t[j]) == 0) {
          dup = true;
          break;
        }
      }
      if (!dup) pushFlat(t[k]);
    }
  }

  void dfsCorner(int row, std::uint32_t cols, std::uint32_t ld, std::uint32_t rd) {
    std::uint32_t avail = full_mask & ~(cols | ld | rd);
    if (row == last_row - 1) {
      while (avail != 0U) {
        const std::uint32_t bit = avail & (~avail + 1U);
        avail ^= bit;
        const std::uint32_t last =
            full_mask & ~((cols | bit) | ((ld | bit) >> 1) | ((rd | bit) << 1));
        if (last != 0U) {
          board[row] = __builtin_ctz(bit);
          board[last_row] = __builtin_ctz(last);
          emitOrbitCorner();
        }
      }
      return;
    }

    while (avail != 0U) {
      const std::uint32_t bit = avail & (~avail + 1U);
      avail ^= bit;
      board[row] = __builtin_ctz(bit);
      dfsCorner(row + 1, cols | bit, (ld | bit) >> 1, (rd | bit) << 1);
    }
  }

  void dfsGeneral(int row, std::uint32_t cols, std::uint32_t ld,
                  std::uint32_t rd, int d) {
    std::uint32_t avail = row_allow[row] & ~(cols | ld | rd);
    if (row == last_row - 1) {
      const std::uint32_t allow_last = row_allow[last_row];
      while (avail != 0U) {
        const std::uint32_t bit = avail & (~avail + 1U);
        avail ^= bit;
        const std::uint32_t last =
            allow_last & ~((cols | bit) | ((ld | bit) >> 1) | ((rd | bit) << 1));
        if (last != 0U) {
          board[row] = __builtin_ctz(bit);
          board[last_row] = __builtin_ctz(last);
          emitOrbitGeneral(d);
        }
      }
      return;
    }

    while (avail != 0U) {
      const std::uint32_t bit = avail & (~avail + 1U);
      avail ^= bit;
      board[row] = __builtin_ctz(bit);
      dfsGeneral(row + 1, cols | bit, (ld | bit) >> 1, (rd | bit) << 1, d);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n <= 0 || n > MAX_N) return {};
  if (n == 1) return {{0}};
  if (n < 4) return {};

  NormalSolver solver(n);
  const int half = n >> 1;

  // Kasus 1: d = 0 (ada ratu di sudut (0, 0)).
  solver.board[0] = 0;
  solver.dfsCorner(1, 1U, 0U, 2U);

  // Kasus 2: 1 <= d < n / 2 (jarak minimum ratu tepi ke sudut adalah d).
  const std::uint32_t edge_cols = 1U | (1U << (n - 1));
  for (int d = 1; d < half; ++d) {
    for (int r = 1; r < n - 1; ++r) {
      solver.row_allow[r] =
          (r < d || r > n - 1 - d) ? (solver.full_mask & ~edge_cols) : solver.full_mask;
    }
    const std::uint32_t low = (1U << d) - 1U;
    solver.row_allow[n - 1] = solver.full_mask & ~(low | (low << (n - d)));

    const std::uint32_t bit0 = 1U << d;
    solver.board[0] = d;
    solver.dfsGeneral(1, bit0, bit0 >> 1, bit0 << 1, d);
  }

  // Konversi flat buffer ke std::vector<std::vector<int>> dengan tepat 1 kali reserve.
  const size_t total = solver.flat.size() / static_cast<size_t>(n);
  std::vector<std::vector<int>> results;
  results.reserve(total);
  for (size_t i = 0; i < total; ++i) {
    const std::uint8_t* src = solver.flat.data() + i * static_cast<size_t>(n);
    std::vector<int> row_sol(static_cast<size_t>(n));
    for (int r = 0; r < n; ++r) {
      row_sol[static_cast<size_t>(r)] = static_cast<int>(src[r]);
    }
    results.push_back(std::move(row_sol));
  }

  return results;
}
