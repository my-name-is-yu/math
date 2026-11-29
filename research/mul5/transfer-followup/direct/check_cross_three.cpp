// c++ -std=c++17 -O3 check_cross_three.cpp -o check_cross_three
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Matrix = std::uint64_t;  // (i,j) is bit 6*i+j
using List = std::vector<int>;

struct MatrixData {
    int rank = 0;
    int row_plane = 0;
    int col_plane = 0;
};

int binary_rank(const List& rows) {
    std::array<int, 6> pivot{};
    int rank = 0;
    for (int x : rows) {
        while (x != 0) {
            int j = 31 - __builtin_clz(x);
            if (pivot[j]) {
                x ^= pivot[j];
            } else {
                pivot[j] = x;
                ++rank;
                break;
            }
        }
    }
    return rank;
}

int wedge(int x, int y) {
    int result = 0;
    int bit = 0;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j, ++bit)
            result |= ((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << bit;
    return result;
}

int skew_rank(int w) {
    List rows(6);
    int bit = 0;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j, ++bit)
            if ((w >> bit) & 1) {
                rows[i] |= 1 << j;
                rows[j] |= 1 << i;
            }
    return binary_rank(rows);
}

Matrix outer(int x, int y) {
    Matrix m = 0;
    for (int i = 0; i < 6; ++i)
        if ((x >> i) & 1) m |= Matrix(y) << (6 * i);
    return m;
}

int row_plane(const List& rows) {
    int x = 0;
    for (int y : rows) {
        if (y == 0) continue;
        if (x == 0) x = y;
        else if (x != y) return wedge(x, y);
    }
    throw std::runtime_error("rank two matrix lacked a row basis");
}

MatrixData describe(Matrix m) {
    List rows(6), cols(6);
    for (int i = 0; i < 6; ++i) rows[i] = (m >> (6*i)) & 63;
    int rank = binary_rank(rows);
    if (rank != 2) return {rank, 0, 0};
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 6; ++j)
            cols[i] |= ((rows[j] >> i) & 1) << j;
    return {2, row_plane(rows), row_plane(cols)};
}

// Enumerate ordered lists of vectors modulo independent change of ambient
// basis. Each first vector outside its predecessors' span introduces the
// next coordinate. Each rank-two matrix uses a pair of independent vectors.
std::vector<List> vector_lists(const List& ranks) {
    List second;
    for (int r : ranks) {
        second.push_back(false);
        if (r == 2) second.push_back(true);
    }
    std::vector<List> lists;
    List current(second.size());
    auto build = [&](auto self, std::size_t i, int dim) -> void {
        if (i == second.size()) {
            lists.push_back(current);
            return;
        }
        for (int x = 1; x <= (1 << dim); ++x) {
            if (second[i] && current[i-1] == x) continue;
            current[i] = x;
            self(self, i+1, dim+(x == (1 << dim)));
        }
    };
    build(build, 0, 0);
    return lists;
}

int main() {
    std::array<int, 32768> rank_look{};
    for (int v = 0; v < 32768; ++v) rank_look[v] = skew_rank(v);
    std::uint64_t candidates = 0;
    std::map<std::array<int,4>, std::uint64_t> cases;
    for (int num_twos = 0; num_twos <= 3; ++num_twos) {
        List ranks(3, 1);
        std::fill(ranks.begin(), ranks.begin()+num_twos, 2);
        auto configs = vector_lists(ranks);
        for (const List& left : configs) for (const List& right : configs) {
            std::array<Matrix,8> mats{};
            int offset = 0;
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < ranks[i]; ++j, ++offset)
                    mats[1 << i] ^= outer(left[offset], right[offset]);
            std::array<MatrixData,8> data{};
            int single_labels = 0, coupled_labels = 0, rank_one_span = 1;
            bool independent = true;
            for (int label = 1; label < 8; ++label) {
                int low = label & -label;
                if (label != low) mats[label] = mats[low] ^ mats[label ^ low];
                data[label] = describe(mats[label]);
                independent &= data[label].rank != 0;
                if (data[label].rank == 1) {
                    ++single_labels;
                    int old = rank_one_span;
                    for (int j = 0; j < 8; ++j)
                        if ((old >> j) & 1) rank_one_span |= 1 << (j ^ label);
                }
                if (data[label].rank == 2) coupled_labels |= 1 << label;
            }
            int coupled_count = __builtin_popcount(coupled_labels);
            if (!independent || coupled_count < 3) continue;
            ++candidates;

            int max_row_rank = 0, max_col_rank = 0;
            for (int subset = coupled_labels; subset; subset = (subset-1) & coupled_labels) {
                int cross = 0, row_form = 0, col_form = 0;
                for (int j = 1; j < 8; ++j) if ((subset >> j) & 1) {
                    cross ^= j;
                    row_form ^= data[j].row_plane;
                    col_form ^= data[j].col_plane;
                }
                if ((rank_one_span >> cross) & 1) {
                    max_row_rank = std::max(max_row_rank, rank_look[row_form]);
                    max_col_rank = std::max(max_col_rank, rank_look[col_form]);
                }
            }
            if (max_row_rank >= 4 && max_col_rank >= 4)
                ++cases[{single_labels, coupled_count, max_row_rank, max_col_rank}];
        }
    }
    const decltype(cases) expected{{{0,4,4,4},1512}, {{0,5,4,4},5616}};
    if (candidates != 867419 || cases != expected)
        throw std::runtime_error("unexpected rank-three cross classes");
    std::cout << candidates << " normalized triples with at least three rank-two labels\n";
    for (auto [key,count] : cases)
        std::cout << count << " configurations with " << key[0] << " rank-one labels, "
                  << key[1] << " rank-two labels, side ranks " << key[2] << "," << key[3] << "\n";
}
