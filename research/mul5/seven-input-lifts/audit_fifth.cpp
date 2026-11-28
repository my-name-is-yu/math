// Independently search gate five on seven raw input coordinates for every
// four-gate state supplied by two_directions.cpp. Usage: audit_fifth MANIFEST
// One record per line: d h j t, four zero-padded 32-digit hexadecimal ANFs.
// Bit S denotes the squarefree monomial indexed by the binary subset S.
// d is the first product, h and j are independent higher-degree generators,
// and t is the first rank-six return. The manifest has no headers or trailers.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Poly = __uint128_t;
using Inputs = std::array<Poly, 11>;
using Pivots = std::array<Poly, 128>;

struct Degrees {
    Poly quadratic = 0;
    Poly high = 0;
    Degrees() {
        for (unsigned subset = 0; subset < 128; ++subset) {
            int size = std::popcount(subset);
            if (size == 2) quadratic |= Poly(1) << subset;
            if (size > 2) high |= Poly(1) << subset;
        }
    }
};
const Degrees degrees;

Poly read_hex(const std::string& s) {
    if (s.size() != 32 || s.find_first_not_of("0123456789abcdefABCDEF") != std::string::npos)
        throw std::runtime_error("expected exactly 32 hexadecimal digits per ANF");
    return (Poly(std::stoull(s.substr(0,16), nullptr, 16)) << 64)
           | std::stoull(s.substr(16), nullptr, 16);
}

Poly multiply(Poly a, Poly b) {
    Poly result = 0;
    for (unsigned i = 0; i < 128; ++i) if ((a >> i) & 1)
        for (unsigned j = 0; j < 128; ++j) if ((b >> j) & 1)
            result ^= Poly(1) << (i | j);
    return result;
}

int top(Poly word) {
    const auto high = std::uint64_t(word >> 64);
    return high ? 63 + std::bit_width(high) : std::bit_width(std::uint64_t(word)) - 1;
}

// Eliminate high coefficients, carrying every quadratic coefficient through
// the same operations. A zero high remainder yields a quadratic combination.
Poly insert_high(Poly word, Pivots& basis) {
    while (word & degrees.high) {
        auto pivot = top(word & degrees.high);
        if (!basis[pivot]) {
            basis[pivot] = word;
            return 0;
        }
        word ^= basis[pivot];
    }
    return word;
}

bool rank_six(Poly word) {
    std::array<unsigned,7> rows{};
    for (int i = 1; i < 7; ++i) for (int j = 0; j < i; ++j) {
        if (word >> ((1 << i) | (1 << j)) & 1) {
            rows[i] |= 1 << j;
            rows[j] |= 1 << i;
        }
    }
    int rank = 0;
    for (int col = 0; col < 7; ++col) {
        int next = rank;
        while (next < 7 && !(rows[next] >> col & 1)) ++next;
        if (next == 7) continue;
        std::swap(rows[rank], rows[next]);
        for (int j = rank+1; j < 7; ++j)
            if (rows[j] >> col & 1) rows[j] ^= rows[rank];
        ++rank;
    }
    return rank == 6;
}

void check_record(const std::array<Poly,4>& record) {
    auto [d, h, j, t] = record;
    if (d != (Poly(1) << 3) || (t & ~degrees.quadratic) || !rank_six(t) ||
        !(h & degrees.high) || !(j & degrees.high) || !((h ^ j) & degrees.high))
        throw std::runtime_error("invalid four-gate state");

    Inputs wires{};
    for (int i = 0; i < 7; ++i) wires[i] = Poly(1) << (1 << i);
    std::copy(record.begin(),record.end(),wires.begin()+7);

    Pivots prior{};
    insert_high(h,prior);
    insert_high(j,prior);
    std::array<Inputs,11> products{};
    for (unsigned a = 0; a < wires.size(); ++a) for (unsigned b = 0; b <= a; ++b) {
        auto word = multiply(wires[a],wires[b]);
        for (int k = 127; k >= 0; --k) if (word >> k & 1) word ^= prior[k];
        products[a][b] = products[b][a] = word & (degrees.high | degrees.quadratic);
    }

    // In Gray order, one first-factor wire toggles per step. columns then
    // consists of its products with every possible second-factor basis wire.
    // A constant in either factor only adds a prior wire or constant.
    Inputs columns{};
    for (unsigned step = 1; step < (1u << wires.size()); ++step) {
        unsigned toggle = std::countr_zero(step);
        for (unsigned k = 0; k < wires.size(); ++k) columns[k] ^= products[toggle][k];
        Pivots pivots{};
        std::vector<Poly> shadows{0};
        for (auto col : columns) {
            auto q = insert_high(col, pivots);
            // The least representative modulo <d,t> is a linear projection.
            q = std::min({q, q^d, q^t, q^d^t});
            if (std::find(shadows.begin(),shadows.end(),q) != shadows.end()) continue;
            auto size = shadows.size();
            for (std::size_t i = 0; i < size; ++i) shadows.push_back(shadows[i] ^ q);
        }
        // Adding t interchanges the two forms tested. Both d adjustments
        // remain possible. The zero coset cannot contribute a rank-six plane.
        for (auto q : shadows) if (q)
            for (auto candidate : {q, q^d})
                if (rank_six(candidate) && rank_six(candidate ^ t))
                    throw std::runtime_error("found a second rank-six return");
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: audit_fifth MANIFEST\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    if (!input) throw std::runtime_error("could not open manifest");
    std::string line;
    unsigned records = 0;
    while (std::getline(input,line)) {
        std::istringstream words(line);
        std::array<Poly,4> state;
        std::string hex;
        for (auto& p : state) {
            if (!(words >> hex)) throw std::runtime_error("incomplete state");
            p = read_hex(hex);
        }
        if (words >> hex) throw std::runtime_error("extra field on state line");
        check_record(state);
        ++records;
    }
    if (!input.eof() || records != 1938) throw std::runtime_error("incomplete manifest");
    std::cout << "Gate five: 1938 four-gate records, 2047 full-coordinate first "
                 "factors per record, zero second rank-six returns.\n";
}
