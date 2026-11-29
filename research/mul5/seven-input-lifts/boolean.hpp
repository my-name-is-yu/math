// Truth tables and squarefree ANF on the same 128 subset indices.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

using Table = __uint128_t;
using Tables = std::vector<Table>;

inline void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

inline const Tables inputs = [] {
    Tables result(7);
    for (int x = 0; x < 128; ++x)
        for (int i = 0; i < 7; ++i)
            result[i] |= Table((x >> i) & 1) << x;
    return result;
}();

inline Table degree_mask(int low, int high) {
    Table result = 0;
    for (unsigned m = 0; m < 128; ++m) {
        int degree = std::popcount(m);
        if (low <= degree && degree <= high) result |= Table(1) << m;
    }
    return result;
}

inline const Table quadratic = degree_mask(2, 2);
inline const Table higher = degree_mask(3, 7);

inline Table mobius(Table t) {
    for (int i = 0; i < 7; ++i)
        t ^= (t & ~inputs[i]) << (1 << i);
    return t;
}

inline Tables span(const Tables& rows) {
    Tables out{0};
    for (auto row : rows) {
        auto size = out.size();
        for (std::size_t i = 0; i < size; ++i) out.push_back(out[i] ^ row);
    }
    return out;
}

inline int weight(Table t) {
    return std::popcount(std::uint64_t(t)) + std::popcount(std::uint64_t(t >> 64));
}

inline int polar_rank(Table anf) {
    std::array<unsigned, 7> pivots{};
    int rank = 0;
    for (int i = 0; i < 7; ++i) {
        unsigned row = 0;
        for (int j = 0; j < 7; ++j)
            if (i != j && ((anf >> ((1 << i) | (1 << j))) & 1)) row |= 1u << j;
        while (row) {
            auto k = std::bit_width(row) - 1;
            if (!pivots[k]) {
                pivots[k] = row;
                ++rank;
                break;
            }
            row ^= pivots[k];
        }
    }
    return rank;
}
