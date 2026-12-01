#pragma GCC optimize("O3,unroll-loops")

#include <vector>
#include <cstdint>
#include <cmath>
#include <utility>

#include "nqueens.h"

// 1. Definisikan Struct di luar fungsi (diizinkan oleh aturan poin 3)
struct PreplacedSolver {
    int n;
    uint64_t full_mask;
    int board[32];
    bool is_preplaced[32];
    uint64_t static_threats[32];
    std::vector<std::vector<int>> results;

    // Constructor untuk inisialisasi state
    PreplacedSolver(int size) : n(size) {
        full_mask = (1ULL << n) - 1;
        for (int i = 0; i < n; ++i) {
            is_preplaced[i] = false;
            static_threats[i] = 0ULL;
        }
        results.reserve(10000); // Mencegah realokasi heap berlebih
    }

    // Fungsi DFS sekarang menjadi member dari struct
    void dfs(int row, uint64_t dyn_cols, uint64_t dyn_ld, uint64_t dyn_rd) {
        if (row == n) {
            results.emplace_back(board, board + n);
            return;
        }

        if (is_preplaced[row]) {
            uint64_t dyn_threats = dyn_cols | dyn_ld | dyn_rd;
            if (dyn_threats & (1ULL << board[row])) {
                return; 
            }
            dfs(row + 1, dyn_cols, dyn_ld >> 1, dyn_rd << 1);
            return;
        }

        uint64_t avail = full_mask & ~(dyn_cols | dyn_ld | dyn_rd | static_threats[row]);
        
        while (avail) {
            uint64_t p = avail & -avail;
            avail ^= p;
            
            board[row] = __builtin_ctzll(p);
            dfs(row + 1, dyn_cols | p, (dyn_ld | p) >> 1, (dyn_rd | p) << 1);
        }
    }
};

// 2. Fungsi utama yang dipanggil oleh grader
std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
    if (n <= 0) return {};

    // Inisialisasi object solver (hidup di dalam scope lokal, bukan global)
    PreplacedSolver solver(n);

    // Validasi awal konflik preplaced
    for (size_t i = 0; i < preplaced.size(); ++i) {
        int r1 = preplaced[i].first;
        int c1 = preplaced[i].second;
        for (size_t j = i + 1; j < preplaced.size(); ++j) {
            int r2 = preplaced[j].first;
            int c2 = preplaced[j].second;
            if (r1 == r2 || c1 == c2 || std::abs(r1 - r2) == std::abs(c1 - c2)) {
                return solver.results; 
            }
        }
    }

    // Pre-computing ancaman statis ke dalam instance struct
    for (const auto& pq : preplaced) {
        int pr = pq.first;
        int pc = pq.second;
        solver.is_preplaced[pr] = true;
        solver.board[pr] = pc;
        
        for (int r = 0; r < n; ++r) {
            solver.static_threats[r] |= (1ULL << pc);
            
            int d1 = pc + (r - pr);
            if (d1 >= 0 && d1 < n) solver.static_threats[r] |= (1ULL << d1);
            
            int d2 = pc - (r - pr);
            if (d2 >= 0 && d2 < n) solver.static_threats[r] |= (1ULL << d2);
        }
    }

    // Mulai pencarian
    solver.dfs(0, 0, 0, 0);

    return solver.results;
}