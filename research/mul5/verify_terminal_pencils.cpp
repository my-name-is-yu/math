// Certify the six additional terminal columns by every output-space flag in
// each eight-dimensional projection. The scalar-pencil bounds use a
// rank-saturation intersection test and Mirwald--Schnorr's two-output
// transfer. This verification does not assume GF(16) complexity nine.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using U = unsigned;
using Rows = std::vector<U>;

void check(bool condition) {
    if (!condition) throw std::logic_error("certificate invariant failed");
}

Rows reduced(const Rows& rows) {
    std::array<U, 10> pivots{};
    for (U x : rows) {
        for (int i = 9; i >= 0; --i) {
            if (!(x >> i & 1)) continue;
            if (pivots[i]) x ^= pivots[i];
            else { pivots[i] = x; break; }
        }
    }
    for (U i = 0; i < 10; ++i)
        if (pivots[i])
            for (U j = i + 1; j < 10; ++j)
                if (pivots[j] >> i & 1) pivots[j] ^= pivots[i];
    Rows result;
    for (U x : pivots) if (x) result.push_back(x);
    return result;
}

bool dot(U a, U b) { return std::popcount(a & b) % 2; }

// The linear map for the alternating polar of the selected product output.
U apply_polar(U mask, U x) {
    U y = 0;
    for (U i = 0; i < 5; ++i) {
        const U hankel = (mask >> i) & 31;
        y |= U(dot(hankel, x >> 5)) << i;
        y |= U(dot(hankel, x & 31)) << (5 + i);
    }
    return y;
}

struct Polars {
    std::array<std::array<int, 1024>, 512> preimage;
    std::array<unsigned, 512> halfRank{};
    std::array<std::array<signed char, 512>, 512> limits;
    Polars() {
        for (U a = 0; a < 512; ++a) {
            preimage[a].fill(-1);
            limits[a].fill(-1);
            for (U x = 0; x < 1024; ++x) preimage[a][apply_polar(a, x)] = int(x);
            U size = std::count_if(preimage[a].begin(), preimage[a].end(), [](int x) { return x >= 0; });
            check(std::has_single_bit(size) && std::countr_zero(size) % 2 == 0);
            halfRank[a] = std::countr_zero(size) / 2;
        }
    }
    // The common active products must span a nondegenerate subspace for
    // each inverse polar on the common image. Preimages define that inverse
    // there because any difference of preimages belongs to the radical.
    U common_cap(U a, U b) {
        if (limits[a][b] >= 0) return limits[a][b];
        Rows intersection;
        for (U w = 1; w < 1024; ++w)
            if (preimage[a][w] >= 0 && preimage[b][w] >= 0) intersection.push_back(w);
        const Rows basis = reduced(intersection);
        U cap = 5;
        for (U scalar : {a, b}) {
            Rows gram;
            for (U u : basis) {
                U row = 0;
                for (U j = 0; j < basis.size(); ++j)
                    row |= U(dot(preimage[scalar][u], basis[j])) << j;
                gram.push_back(row);
            }
            const U r = reduced(gram).size();
            check(r % 2 == 0);
            cap = std::min(cap, r / 2);
        }
        limits[a][b] = limits[b][a] = static_cast<signed char>(cap);
        return cap;
    }

    U pencil(U a, U b) {
        const std::array<U, 3> tags{a,b,a ^ b};
        const std::array<U, 3> r{halfRank[a], halfRank[b], halfRank[a ^ b]};
        const U start = (r[0] + r[1] + r[2] + 1) / 2;
        for (U k = start; k <= r[0] + r[1]; ++k) {
            for (U ab = 0; ab <= k; ++ab) for (U bc = 0; bc <= k - ab; ++bc) {
                const U ca = k - ab - bc;
                const std::array<U, 3> groups{ab,bc,ca}, weights{ca+ab,ab+bc,bc+ca};
                bool possible = true;
                for (U i = 0; i < 3; ++i) {
                    const U j = (i+1)%3;
                    if (weights[i] < r[i]) { possible = false; break; }
                    if (groups[i] && weights[i] == r[i] && weights[j] == r[j]
                        && groups[i] > common_cap(tags[i], tags[j])) { possible = false; break; }
                }
                if (possible) return k;
            }
        }
        throw std::logic_error("separate scalar upper bound missed");
    }
};

std::uint64_t encode(const Rows& orderedBasis) {
    std::uint64_t word = 0;
    for (U x : orderedBasis) word = (word << 8) | x;
    return word;
}

void check_terminal(U c, Polars& polars) {
    Rows annihilator;
    for (U i = 0; i < 512; ++i) if (!dot(i, c)) annihilator.push_back(i);
    Rows outputBasis = reduced(annihilator);
    check(outputBasis.size() == 8);
    std::array<U, 256> actual{};
    for (U v = 0; v < 256; ++v)
        for (U i = 0; i < 8; ++i) if (v >> i & 1) actual[v] ^= outputBasis[i];
    std::unordered_map<std::uint64_t, U> previous, current;
    for (int d = 1; d <= 8; ++d) {
        current.clear();
        for (U pivots = 1; pivots < 256; ++pivots) {
            if (std::popcount(pivots) != d) continue;
            Rows pivot, free;
            for (U p = 0; p < 8; ++p) if (pivots >> p & 1) {
                pivot.push_back(1 << p);
                for (U j = 0; j < p; ++j) if (!(pivots >> j & 1))
                    free.push_back(8*(pivot.size()-1)+j);
            }
            for (U choice = 0; choice < (1u << free.size()); ++choice) {
                Rows rows = pivot;
                for (U j = 0; j < free.size(); ++j)
                    if (choice >> j & 1) rows[free[j]/8] |= 1u << (free[j]%8);
                U lower;
                if (d == 1) lower = polars.halfRank[actual[rows[0]]];
                else if (d == 2) lower = polars.pencil(actual[rows[0]],actual[rows[1]]);
                else {
                    U minChild = 100, maxChild = 0;
                    for (U normal = 1; normal < (1u << d); ++normal) {
                        const U p = std::countr_zero(normal);
                        Rows child;
                        for (int i = 0; i < d; ++i) if (U(i) != p)
                            child.push_back(rows[i] ^ (normal >> i & 1 ? rows[p] : 0));
                        // The least marked pivot is removed, so the result is
                        // still in RREF with leading bits ordered increasingly.
                        U cost = previous.at(encode(child));
                        minChild = std::min(minChild, cost);
                        maxChild = std::max(maxChild, cost);
                    }
                    lower = std::max(maxChild, minChild + 1);
                }
                check(current.emplace(encode(rows), lower).second);
            }
        }
        static const U gaussian[9]{1,255,10795,97155,200787,97155,10795,255,1};
        check(current.size() == gaussian[d]);
        previous.swap(current);
    }
    const U lower = previous.begin()->second;
    check(lower == 11);
    std::cout << "Terminal " << c << ": projected lower bound " << lower << '\n';
}

int main() {
    static Polars polars;
    for (U c : {151,233,302,315,441,466}) check_terminal(c, polars);
}
