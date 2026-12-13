// Solver Walled N-Queens (#629): Branch & Bound pada graf serangan + Segmen (klik) + Matching bipartit
// + Dua tahap (cari ukuran optimum, lalu kumpulkan semua papan) + Bitset 192-bit.
// - Segmen = sel berurutan tanpa wall pada satu baris/kolom/diagonal/anti-diagonal; tiap segmen maks 1 ratu.
// - Branching per segmen (ratu di sel ke-i, atau segmen kosong) -> tiap papan tercapai sekali, tanpa duplikat.
// - Bound: min(jumlah segmen aktif, matching baris-kolom, matching diagonal-antidiagonal); pangkas bila < target.
// - Papan tanpa wall -> kembali ke Normal (bitmask + simetri cermin).
// 0 global/static scope; semua state di dalam struct.
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

// Bitset 192 bit untuk himpunan sel (indeks = baris * n + kolom); cukup untuk 12 x 12 = 144 sel.
struct B {
  unsigned long long w[3];
  B() { w[0] = w[1] = w[2] = 0; }
  bool any() const { return (w[0] | w[1] | w[2]) != 0; }
  void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  B operator&(const B& o) const {
    B r;
    r.w[0] = w[0] & o.w[0];
    r.w[1] = w[1] & o.w[1];
    r.w[2] = w[2] & o.w[2];
    return r;
  }
  B andNot(const B& o) const {
    B r;
    r.w[0] = w[0] & ~o.w[0];
    r.w[1] = w[1] & ~o.w[1];
    r.w[2] = w[2] & ~o.w[2];
    return r;
  }
  int count() const { return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]); }
};

// State pencarian.
struct Solver {
  int n = 0;
  std::vector<B> att;  // att[sel] = sel yang diserang ratu di sel itu
  std::vector<B> seg;  // semua segmen, per arah: baris, kolom, diagonal, anti-diagonal
  std::vector<int> segOf[4];  // sel -> indeks segmen, per arah
  // Untuk matching (jalur augmenting). visStamp tidak diinisialisasi eksplisit (aman: memori awal WASM nol).
  int matchOwner[200], visStamp[200], stamp = 0; 
  int typeStart[5] = {0, 0, 0, 0, 0};
  std::vector<std::pair<int, int>> stack;
  std::vector<std::vector<std::pair<int, int>>> best;  // papan optimum (tahap 2)
  int bestSize = -1;

  // Bangun kandidat awal, sel yang diserang (att), dan segmen dari grid.
  void build(const std::vector<std::string>& grid, B& cand) {
    const int dr[4] = {0, 1, 1, 1}, dc[4] = {1, 0, 1, -1};
    auto wall = [&](int r, int c) { return grid[r][c] == 'W'; };
    auto in = [&](int r, int c) { return r >= 0 && r < n && c >= 0 && c < n; };
    att.assign(n * n, B());
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c) {
        if (wall(r, c)) continue;
        cand.set(r * n + c);
        for (int d = 0; d < 4; ++d)
          for (int s = -1; s <= 1; s += 2) {
            int rr = r + s * dr[d], cc = c + s * dc[d];
            while (in(rr, cc) && !wall(rr, cc)) {
              att[r * n + c].set(rr * n + cc);
              rr += s * dr[d];
              cc += s * dc[d];
            }
          }
      }
    for (int d = 0; d < 4; ++d) segOf[d].assign(n * n, -1);
    // Segmen: dimulai di sel bebas yang sel sebelumnya (pada arah ini) wall / di luar papan.
    for (int d = 0; d < 4; ++d) {
      typeStart[d] = static_cast<int>(seg.size());
      for (int r = 0; r < n; ++r)
        for (int c = 0; c < n; ++c) {
          if (wall(r, c)) continue;
          int pr = r - dr[d], pc = c - dc[d];
          if (in(pr, pc) && !wall(pr, pc)) continue;
          B m;
          int rr = r, cc = c;
          const int id = static_cast<int>(seg.size());
          while (in(rr, cc) && !wall(rr, cc)) {
            m.set(rr * n + cc);
            segOf[d][rr * n + cc] = id;
            rr += dr[d];
            cc += dc[d];
          }
          seg.push_back(m);
        }
    }
    typeStart[4] = static_cast<int>(seg.size());
  }

  bool findOnly = true;  // true = tahap 1 (cari ukuran optimum), false = tahap 2 (kumpulkan papan)

  void record(int cur) {
    if (findOnly) {
      if (cur > bestSize) bestSize = cur;
    } else if (cur == bestSize) {
      best.push_back(stack);
    }
  }

  // Jalur augmenting (Kuhn) untuk matching bipartit antar-segmen.
  bool augment(int a, int da, int db, const B& cand) {
    const B cells = seg[a] & cand;
    for (int w = 0; w < 3; ++w) {
      unsigned long long bits = cells.w[w];
      while (bits) {
        const int cell = w * 64 + __builtin_ctzll(bits);
        bits &= bits - 1;
        const int j = segOf[db][cell] - typeStart[db];
        if (visStamp[j] == stamp) continue;
        visStamp[j] = stamp;
        if (matchOwner[j] < 0 || augment(matchOwner[j], da, db, cand)) {
          matchOwner[j] = a;
          return true;
        }
      }
    }
    return false;
  }

  // Maximum matching antara segmen arah da dan arah db (sisi = sel kandidat). Tiap ratu memakai satu segmen
  // dari tiap arah dan tidak ada dua ratu yang berbagi segmen, jadi jumlah ratu <= ukuran matching ini.
  int matching(int da, int db, const B& cand) {
    const int nb = typeStart[db + 1] - typeStart[db];
    for (int j = 0; j < nb; ++j) matchOwner[j] = -1;
    int size = 0;
    for (int a = typeStart[da]; a < typeStart[da + 1]; ++a) {
      if (!(seg[a] & cand).any()) continue;
      ++stamp;
      if (augment(a, da, db, cand)) ++size;
    }
    return size;
  }

  // Satu simpul branch and bound (cand = sel kandidat, cur = jumlah ratu terpasang).
  void dfs(const B& cand, int cur) {
    if (!cand.any()) {
      record(cur);
      return;
    }
    const int need = findOnly ? bestSize + 1 : bestSize;  // tahap 1 hanya mengejar papan yang LEBIH baik
    // Bound 1: jumlah segmen aktif per arah (tiap segmen maks 1 ratu).
    int cnt[4], minK[4], minIdx[4];
    int bound = 1 << 20;
    for (int d = 0; d < 4; ++d) {
      cnt[d] = 0;
      minK[d] = 1 << 20;
      minIdx[d] = -1;
      for (int i = typeStart[d]; i < typeStart[d + 1]; ++i) {
        int k = (seg[i] & cand).count();
        if (k) {
          ++cnt[d];
          if (k < minK[d]) {
            minK[d] = k;
            minIdx[d] = i;
          }
        }
      }
      if (cnt[d] < bound) {
        bound = cnt[d];
        if (cur + bound < need) return;
      }
    }
    // Bound 2: maximum matching, lebih ketat dari jumlah segmen.
    if (cur + matching(0, 1, cand) < need) return;  // baris vs kolom
    if (cur + matching(2, 3, cand) < need) return;  // diagonal vs anti-diagonal
    // Bercabang pada arah yang menentukan bound (cnt terkecil): cabang "segmen kosong" menurunkan bound-nya dan
    // langsung terpangkas bila bound sedang ketat. Antar arah yang sama ketat, pilih segmen berkandidat paling sedikit.
    int pick = -1, pickK = 1 << 20;
    for (int d = 0; d < 4; ++d)
      if (cnt[d] == bound && minK[d] < pickK) {
        pickK = minK[d];
        pick = minIdx[d];
      }

    // Cabang: ratu di tiap sel segmen terpilih, lalu cabang segmen kosong.
    const B choices = seg[pick] & cand;
    for (int w = 0; w < 3; ++w) {
      unsigned long long bits = choices.w[w];
      while (bits) {
        int b = __builtin_ctzll(bits);
        bits &= bits - 1;
        int cell = w * 64 + b;
        B next = cand.andNot(att[cell]);
        next.w[w] &= ~(1ULL << b);
        stack.emplace_back(cell / n, cell % n);
        dfs(next, cur + 1);
        stack.pop_back();
      }
    }
    dfs(cand.andNot(seg[pick]), cur);  // segmen ini tanpa ratu
  }
};

// Papan tanpa wall: maksimum ratu = N (satu per baris, N >= 4) dan papan terbaiknya adalah semua solusi N-Queens biasa.
// Dicari dengan bitmask backtracking + simetri cermin (lihat normal-bitmask.cpp), lalu diubah ke daftar (baris, kolom).
// Jalur tanpa wall: backtracking bitmask (c, ld, rd) seperti Normal.
struct Plain {
  int n;
  unsigned full;
  int cols[16];
  std::vector<std::vector<std::pair<int, int>>>* out;

  void emit(bool mirror) {
    std::vector<std::pair<int, int>> a(n);
    for (int i = 0; i < n; ++i) a[i] = std::make_pair(i, cols[i]);
    out->push_back(std::move(a));
    if (mirror) {
      std::vector<std::pair<int, int>> m(n);
      for (int i = 0; i < n; ++i) m[i] = std::make_pair(i, n - 1 - cols[i]);
      out->push_back(std::move(m));
    }
  }
  void go(int row, unsigned c, unsigned ld, unsigned rd, bool mirror) {
    if (row == n) {
      emit(mirror);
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

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  bool noWall = true;
  for (int r = 0; r < n && noWall; ++r)
    for (int c = 0; c < n; ++c)
      if (grid[r][c] == 'W') {
        noWall = false;
        break;
      }
  // Tanpa wall: cari setengah kiri baris-0 lalu cerminkan; kolom tengah (n ganjil) tanpa cermin.
  if (noWall && n >= 4 && n <= 16) {
    std::vector<std::vector<std::pair<int, int>>> res;
    Plain p;
    p.n = n;
    p.full = (1u << n) - 1;
    p.out = &res;
    for (int c = 0; c < n / 2; ++c) {
      unsigned bit = 1u << c;
      p.cols[0] = c;
      p.go(1, bit, (bit << 1) & p.full, bit >> 1, true);
    }
    if (n & 1) {
      unsigned bit = 1u << (n / 2);
      p.cols[0] = n / 2;
      p.go(1, bit, (bit << 1) & p.full, bit >> 1, false);
    }
    return res;
  }
  // Ada wall: branch and bound dua tahap.
  Solver s;
  s.n = n;
  B cand;
  s.build(grid, cand);
  s.bestSize = 0;
  s.findOnly = true;
  s.dfs(cand, 0);       // tahap 1: ukuran optimum
  s.findOnly = false;
  s.dfs(cand, 0);       // tahap 2: semua papan dengan ukuran optimum
  return std::move(s.best);
}