// Independent finite component of the q=3 mixed-matrix argument.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Rows = std::vector<int>;

int span_size(const Rows& rows) {
    std::uint64_t words = 1;
    for (int x : rows) {
        if ((words >> x) & 1) continue;
        auto old = words;
        while (old) {
            int y = std::countr_zero(old);
            old &= old - 1;
            words |= std::uint64_t(1) << (x ^ y);
        }
    }
    return std::popcount(words);
}

int blade(int x, int y) {
    int value = 0, bit = 0;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j, ++bit)
            value |= ((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << bit;
    return value;
}

int alternating_rank(int f) {
    Rows rows(6);
    for (int i = 0, bit = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j, ++bit)
            if ((f >> bit) & 1) {
                rows[i] |= 1 << j;
                rows[j] |= 1 << i;
            }
    return std::countr_zero(unsigned(span_size(rows)));
}

struct FactorMap {
    Rows rows;                              // canonical row space in the abstract factor space
    std::array<int, 64> applied{};         // apply this binary matrix to a column
};

std::vector<FactorMap> maps(int n, const Rows& blocks) {
    std::vector<FactorMap> out;
    for (int pivot_mask = 0; pivot_mask < (1 << n); ++pivot_mask) {
        Rows rows;
        std::vector<std::pair<int,int>> free;
        for (int i = 0; i < n; ++i) if ((pivot_mask >> i) & 1) {
            int r = rows.size();
            rows.push_back(1 << i);
            for (int j = i+1; j < n; ++j) if (!(pivot_mask >> j & 1))
                free.push_back({r,j});
        }
        for (unsigned choice = 0; choice < (1u << free.size()); ++choice) {
            auto basis = rows;
            for (unsigned j = 0; j < free.size(); ++j)
                if ((choice >> j) & 1) basis[free[j].first] |= 1 << free[j].second;
            FactorMap f{basis};
            for (int x = 0; x < (1 << n); ++x)
                for (unsigned r = 0; r < basis.size(); ++r)
                    f.applied[x] |= (std::popcount(unsigned(x & basis[r])) & 1) << r;
            bool ok = true;
            for (int block : blocks)
                for (int x = block; x; x = (x-1) & block)
                    ok &= f.applied[x] != 0;
            if (ok) out.push_back(f);
        }
    }
    return out;
}

// The rank-two image has exactly three nonzero points. Its unique blade is
// the area of the first pair of different nonzero row images.
int plane_of(const FactorMap& x, const FactorMap& y, int mask) {
    int first = 0;
    for (int r : x.rows) {
        int v = y.applied[r & mask];
        if (v && first && v != first) return blade(first,v);
        if (v) first = v;
    }
    throw std::runtime_error("missing rank-two image");
}

int main() {
    std::array<int,32768> rank{};
    for (int f = 0; f < 32768; ++f) rank[f] = alternating_rank(f);
    long long configurations = 0;
    std::map<std::array<int,4>, long long> types;
    for (int twos = 0; twos <= 3; ++twos) {
        Rows block;
        int n = 0;
        for (int i = 0; i < 3; ++i) {
            int r = 1 + (i < twos);
            block.push_back(((1 << r) - 1) << n);
            n += r;
        }
        auto factors = maps(n, block);
        std::array<int,8> mask{};
        for (int label = 1; label < 8; ++label)
            for (int j = 0; j < 3; ++j) if ((label >> j) & 1) mask[label] ^= block[j];
        for (const auto& left : factors) for (const auto& right : factors) {
            int active = 0, ones = 0, twos_here = 0;
            std::array<int,8> L{}, R{};
            bool independent = true;
            for (int j = 1; j < 8; ++j) {
                Rows images;
                for (int x : left.rows) images.push_back(right.applied[x & mask[j]]);
                int size = span_size(images);
                if (size == 1) { independent = false; break; }
                if (size > 4) continue;
                active |= 1 << j;
                if (size == 2) { ++ones; continue; }
                ++twos_here;
                L[j] = plane_of(right, left, mask[j]);
                R[j] = plane_of(left, right, mask[j]);
            }
            if (!independent || twos_here < 3) continue;
            ++configurations;
            int max_l = 0, max_r = 0;
            for (int s = active; s; s = (s-1) & active) {
                int cross = 0, l = 0, r = 0;
                for (unsigned z = s; z; z &= z-1) {
                    int j = std::countr_zero(z);
                    cross ^= j;
                    l ^= L[j];
                    r ^= R[j];
                }
                if (!cross) {
                    max_l = std::max(max_l,rank[l]);
                    max_r = std::max(max_r,rank[r]);
                }
            }
            if (max_l >= 4 && max_r >= 4)
                ++types[{ones,twos_here,max_l,max_r}];
        }
    }
    const decltype(types) expected{{{0,4,4,4},1512},{{0,5,4,4},5616}};
    std::cout << "total " << configurations << '\n';
    for (auto [t,count] : types)
        std::cout << t[0] << ' ' << t[1] << ' ' << t[2] << ' ' << t[3] << "  " << count << '\n';
    if (configurations != 867419 || types != expected) return 1;
}
