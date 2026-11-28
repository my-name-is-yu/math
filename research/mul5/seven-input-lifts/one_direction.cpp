// Verify the finite weight and collision tests for one high direction on seven
// inputs. The argument connecting the four-gate prefixes to circuits is in PROOF.md.
#include "boolean.hpp"
#include <iostream>
#include <map>
#include <set>

static void verify_weight_bounds() {
    // Enumerate every homogeneous quadratic, then its full affine coset.
    // Compare weight directly with membership in one- and two-product spans.
    std::array<int, 128> index{};
    Tables monomials;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) {
        index[(1<<i) | (1<<j)] = monomials.size();
        monomials.push_back(inputs[i] & inputs[j]);
    }
    const auto linear = span(inputs);
    std::set<int> blades;
    for (auto a : linear) for (auto b : linear) {
        auto q = mobius(a & b) & quadratic;
        int word = 0;
        for (int m = 0; m < 128; ++m)
            if ((q >> m) & 1) word |= 1 << index[m];
        blades.insert(word);
    }
    check(blades.size() == 2668, "affine product count");
    std::vector<unsigned char> cost(1 << 21, 3);
    for (int a : blades) for (int b : blades) cost[a ^ b] = 2;
    for (int a : blades) cost[a] = 1;
    auto truths = span(monomials);
    for (std::size_t q = 0; q < truths.size(); ++q) {
        if (cost[q] == 1) continue;
        for (auto a : linear) {
            auto w = weight(truths[q] ^ a);
            auto light = std::min(w, 128-w);
            check(light >= 48 && (light != 48 || cost[q] <= 2), "quadratic weight bound");
        }
    }
    // Fiber corrections of (p+a*h)(q+b*h)+c*h, with the two low factors
    // p,q and the constant free. For the feedback form (p+h)q count
    // instead against h*q, which can be made strictly lighter than h.
    for (int p : {0,1}) for (int q : {0,1}) for (int h : {0,1})
        for (int a : {0,1}) for (int b : {0,1}) for (int c : {0,1}) {
            int z = ((p ^ (a & h)) & (q ^ (b & h))) ^ (c & h);
            int sum = z + (z^p) + (z^q) + (z^p^q^1);
            check(sum <= 1+2*h, "four fibers");
            if (a == 1 && b == 0 && c == 0) check(sum <= 1+2*(h&q), "high feedback");
        }
}

static void prefix(const Tables& core, unsigned expected_candidates,
                   unsigned expected_stubborn, unsigned expected_pairs) {
    Tables rows = inputs;
    rows.insert(rows.end(), core.begin(), core.end());
    const auto old = span(rows);
    Table core_mask = 0;
    for (auto d : core) core_mask |= mobius(d) & quadratic;
    std::set<Table> cheap;
    for (int a = 0; a < 128; ++a) for (int b = 0; b < 128; ++b)
        cheap.insert(mobius(old[a]&old[b]) & quadratic & ~core_mask);
    std::map<Table, std::set<Table>> stubborn;
    unsigned candidates = 0, unmatched = 0;
    for (unsigned a = 1; a < old.size(); ++a) for (unsigned b = a+1; b < old.size(); ++b) {
        if ((a^b) <= b || b < 128) continue;
        ++candidates;
        Table gate = old[a] & old[b];
        bool light = false;
        // A paid AND on the input-linear parts may be chosen from any basis
        // of the same factor plane. The gate itself only changes by an old wire.
        for (auto [u,v] : {std::pair{a,b}, {a,a^b}, {b,a^b}}) {
            Table paid = old[u & 127] & old[v & 127];
            for (auto f : old) {
                int w = weight(gate ^ f), wp = weight(gate ^ f ^ paid);
                if (std::min({w,128-w,wp,128-wp}) < 32) { light = true; break; }
            }
            if (light) break;
        }
        if (!light) {
            ++unmatched;
            auto anf = mobius(gate);
            stubborn[anf & higher].insert(anf & quadratic & ~core_mask);
        }
    }
    unsigned pairs = 0;
    for (const auto& [h, shadows] : stubborn) {
        if (!h) continue;
        for (auto a : shadows) for (auto b : shadows) if (a < b) {
            ++pairs;
            check(cheap.contains(a^b), "expensive first return with two stubborn births");
        }
    }
    check(candidates == expected_candidates && unmatched == expected_stubborn &&
          pairs == expected_pairs, "prefix census mismatch");
    std::cout << candidates << " factor planes, " << unmatched << " without a paid light representative, "
              << pairs << " nontrivial collision pairs checked.\n";
}

int main() {
    verify_weight_bounds();
    auto ab = inputs[0]&inputs[1], ac = inputs[0]&inputs[2];
    auto cd = inputs[2]&inputs[3], ef = inputs[4]&inputs[5];
    prefix({ab}, 8128, 0, 0);
    prefix({ab, ac}, 40768, 0, 0);
    prefix({ab, cd}, 40768, 0, 0);
    prefix({ab, cd, ef}, 171584, 26784, 21600);
}
