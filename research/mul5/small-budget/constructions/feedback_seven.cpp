// Exact finite part of the seven-gate rank-one argument.
// Quadratic shadows are packed by lexicographic pairs of the seven input indices.
#include "../../seven-input-lifts/boolean.hpp"
#include <iostream>
#include <map>
#include <set>
#include <string>

namespace {
using Word = unsigned;
using Words = std::vector<Word>;
using Buckets = std::map<Table, std::set<Word>>;
using ByReturn = std::map<Word, std::set<std::pair<Table, Word>>>;
const Tables linear = span(inputs);
std::set<Word> blades{0};

Word shadow(Table anf) {
    Word out = 0, k = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j, ++k)
            out |= Word((anf >> ((1 << i) | (1 << j))) & 1) << k;
    return out;
}

Table shadow_table(Word word) {
    Table out = 0;
    int k = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j, ++k)
            if ((word >> k) & 1) out ^= inputs[i] & inputs[j];
    return out;
}

Word representative(Word w, const Words& old) {
    Word result = w;
    for (auto d : old) result = std::min(result, w ^ d);
    return result;
}

bool one_product(Word w, const Words& old) {
    for (auto d : old) if (blades.contains(w ^ d)) return true;
    return false;
}

bool can_lighten_pair(Table p, Table q) {
    for (auto a : linear) for (auto b : linear) {
        auto d = p ^ a, e = q ^ b;
        if (std::min({weight(d|e), weight(~d|e), weight(d|~e), weight(~d|~e)}) < 64)
            return true;
    }
    return false;
}

Buckets initial_births(const Tables& seeds, const Words& old) {
    auto quadratics = span(seeds);
    std::array<std::array<bool,8>,8> possible{};
    for (int i = 1; i < 8; ++i) for (int j = 1; j < 8; ++j)
        possible[i][j] = (i != j) && !can_lighten_pair(quadratics[i], quadratics[j]);
    Tables rows = inputs;
    rows.insert(rows.end(), seeds.begin(), seeds.end());
    auto bank = span(rows);
    Buckets groups;
    for (unsigned i = 1; i < bank.size(); ++i) for (unsigned j = i+1; j < bank.size(); ++j) {
        if (j >= (i ^ j) || !possible[i >> 7][j >> 7]) continue;
        if (weight(bank[i]) != 64 || weight(bank[j]) != 64 || weight(bank[i ^ j]) != 64) continue;
        Table product = bank[i] & bank[j];
        Table anf = mobius(product), h = anf & higher;
        if (!h) continue;
        bool light = false;
        Table a = linear[i & 127], b = linear[j & 127];
        for (auto d : quadratics) for (auto c : {a&b, a&~b, ~a&b, ~a&~b}) {
            int w = weight(product ^ c ^ d);
            if (w < 32 || w > 96) light = true;
        }
        if (!light) groups[h].insert(representative(shadow(anf), old));
    }
    return groups;
}

struct LiftSystem {
    std::array<std::pair<Table,Word>,128> pivot{};
    Words kernel{0};
    static int leading(Table t) {
        auto hi = std::uint64_t(t >> 64);
        return hi ? 63 + std::bit_width(hi) : std::bit_width(std::uint64_t(t))-1;
    }
    void add(Table t, Word selector) {
        while (t) {
            auto& row = pivot[leading(t)];
            if (!row.first) { row = {t, selector}; return; }
            t ^= row.first;
            selector ^= row.second;
        }
        auto previous = kernel;
        for (auto w : previous) kernel.push_back(w ^ selector);
    }
    int solve(Table t) const {
        Word selector = 0;
        while (t) {
            auto row = pivot[leading(t)];
            if (!row.first) return -1;
            t ^= row.first;
            selector ^= row.second;
        }
        return int(selector);
    }
};

int check_feedback(const ByReturn& by_return, const Tables& quadratics, const Words& old) {
    int soluble = 0;
    for (const auto& [r, histories] : by_return) {
        for (auto d : quadratics) for (auto b : quadratics) {
            Table p = shadow_table(r) ^ d;
            Table old_high = mobius(p & b) & higher;
            LiftSystem lifts;
            for (int i = 0; i < 7; ++i) {
                lifts.add(mobius(inputs[i] & b) & higher, 1u << i);
                lifts.add(mobius(inputs[i] & p) & higher, 1u << (i+7));
            }
            for (auto [h, base] : histories) {
                int particular = lifts.solve(h ^ old_high);
                if (particular < 0) continue;
                ++soluble;
                for (auto direction : lifts.kernel) {
                    auto masks = unsigned(particular) ^ direction;
                    Table product = (p ^ linear[masks & 127]) & (b ^ linear[masks >> 7]);
                    Table anf = mobius(product);
                    check((anf & higher) == h, "bad affine lift");
                    Word correction = shadow(anf) ^ base;
                    check(one_product(correction, old) || one_product(correction ^ r, old),
                          "third feedback birth with two-product correction");
                }
            }
        }
    }
    return soluble;
}

void check_chart(const std::string& name, const Tables& seeds) {
    auto quadratics = span(seeds);
    Words old;
    for (auto w : quadratics) old.push_back(shadow(mobius(w)));
    auto groups = initial_births(seeds, old);
    ByReturn by_return;
    int vertices = 0, edges = 0;
    for (const auto& [h, bucket] : groups) {
        vertices += int(bucket.size());
        std::map<Word,std::set<Word>> greater_neighbors;
        for (auto v : bucket) for (auto w : bucket) {
            if (v >= w || one_product(v ^ w, old)) continue;
            ++edges;
            greater_neighbors[v].insert(w);
            by_return[representative(v ^ w, old)].insert({h,v});
        }
        for (const auto& [v, neighbors] : greater_neighbors) for (auto u : neighbors) {
            auto found = greater_neighbors.find(u);
            if (found == greater_neighbors.end()) continue;
            for (auto w : found->second)
                check(!neighbors.contains(w), "triangle of three parallel births");
        }
    }
    int soluble = check_feedback(by_return, quadratics, old);
    std::cout << name << ": " << groups.size() << " high parts, " << vertices << " vertices, "
              << edges << " edges, " << by_return.size() << " return directions, "
              << soluble << " soluble tail systems\n";
}
}

int main() {
    for (unsigned i = 1; i < 128; ++i) for (unsigned j = i+1; j < 128; ++j)
        blades.insert(shadow(mobius(linear[i] & linear[j])));
    check(blades.size() == 2668, "blade count including zero");
    auto ab = inputs[0] & inputs[1], cd = inputs[2] & inputs[3];
    check_chart("ab,cd,ef", {ab,cd,inputs[4]&inputs[5]});
    check_chart("ab,cd,ae", {ab,cd,inputs[0]&inputs[4]});
    check_chart("ab,cd,(a+c)e", {ab,cd,(inputs[0]^inputs[2])&inputs[4]});
}
