// All optimal six-AND wire ambients of the four-output map.
// Build with c++ -O3 -std=c++20. See DOUBLE.md for the gate-to-closure reduction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Labels = std::uint32_t;
using std::vector;

void check(bool condition, const char *reason) {
    if (!condition) throw std::runtime_error(reason);
}

struct Space {
    std::array<Word, 64> row{};

    Word reduce(Word word) const {
        for (int i = 63; i >= 0; --i) {
            if ((word >> i) & 1) word ^= row[i];
        }
        return word;
    }

    void add(Word word) {
        word = reduce(word);
        if (word) row[std::bit_width(word) - 1] = word;
    }

    vector<Word> elements() const {
        vector<Word> result{0};
        for (Word basis : row) {
            if (!basis) continue;
            auto size = result.size();
            for (size_t i = 0; i < size; ++i) result.push_back(result[i] ^ basis);
        }
        return result;
    }

    // In each pair p,p+1, use the factor with p(0)=0. A toggle only adds an old wire.
    vector<Word> factors() const {
        auto result = elements();
        std::erase_if(result, [](Word x) { return (x & 1) != 0; });
        return result;
    }
};

struct ReductionTable {
    std::array<std::array<Word, 256>, 8> chunk{};
    explicit ReductionTable(const Space &space) {
        for (unsigned j = 0; j < 8; ++j) {
            for (unsigned b = 0; b < 256; ++b) chunk[j][b] = space.reduce(Word(b) << (8*j));
        }
    }
    Word operator()(Word word) const {
        Word remainder = 0;
        for (const auto &table : chunk) {
            remainder ^= table[word & 255];
            word >>= 8;
        }
        return remainder;
    }
};

struct LocalMap {
    std::array<Word, 64> linear{};
    std::array<Word, 4> output{};

    LocalMap() {
        for (unsigned point = 0; point < 64; ++point) {
            Word bit = Word(1) << point;
            for (unsigned mask = 0; mask < 64; ++mask) {
                if (std::popcount(mask & point) % 2) linear[mask] |= bit;
            }
            unsigned a = point & 1, b = (point >> 1) & 1, c = (point >> 2) & 1;
            unsigned d = (point >> 3) & 1, e = (point >> 4) & 1, f = point >> 5;
            unsigned u = a & (b ^ d), v = (a ^ c) & d, w = ((a ^ b ^ c) & (a ^ d)) ^ a;
            unsigned P = u ^ w, Q = u ^ v, p = P ^ e, q = Q ^ f, h = p & q;
            unsigned R = h ^ ((p ^ a) & (q ^ d)), T = h ^ ((p ^ b) & (q ^ c));
            std::array vals{P,Q,R,T^u};
            for (size_t i = 0; i < vals.size(); ++i) {
                if (vals[i]) output[i] |= bit;
            }
        }
    }
};

int degree(vector<unsigned> truth) {
    for (size_t step = 1; step < truth.size(); step *= 2) {
        for (size_t i = step; i < truth.size(); ++i) {
            if (i & step) truth[i] ^= truth[i ^ step];
        }
    }
    int result = -1;
    for (size_t i = 0; i < truth.size(); ++i) {
        if (truth[i]) result = std::max(result, std::popcount(i));
    }
    return result;
}

using Plane = std::pair<unsigned, unsigned>;
constexpr std::array<Plane, 3> starters{{{1,10},{5,8},{7,9}}};

void check_high(Word high) {
    vector<unsigned> truth;
    for (unsigned x = 0; x < 64; ++x) truth.push_back((high >> x) & 1);
    check(degree(truth) == 4, "unexpected high degree");
    for (auto [f,g] : starters) {
        vector<unsigned> kernel{0};
        for (unsigned x = 1; x < 64; ++x) {
            if ((std::popcount(x & f) | std::popcount(x & g)) & 1) continue;
            if (std::find(kernel.begin(), kernel.end(), x) != kernel.end()) continue;
            auto size = kernel.size();
            for (size_t j = 0; j < size; ++j) kernel.push_back(kernel[j] ^ x);
        }
        check(kernel.size() == 16, "wrong restriction dimension");
        std::array<bool,4> visited{};
        for (unsigned t = 0; t < 64; ++t) {
            unsigned coset = (std::popcount(t & f) % 2) + 2 * (std::popcount(t & g) % 2);
            if (visited[coset]) continue;
            visited[coset] = true;
            vector<unsigned> section;
            for (unsigned x : kernel) section.push_back((high >> (t^x)) & 1);
            check(degree(section) == 3, "starter section lost its high part");
        }
        check(std::all_of(visited.begin(), visited.end(), [](bool v) {return v;}), "missing coset");
    }
}

// A rule fits in three five-bit coordinates (left operand, right operand, H correction).
// The affine offsets of each actual operand are exhausted before rules are deduplicated.
using Rule = unsigned;
Rule rule(unsigned left, unsigned right, unsigned correction) {
    if (left > right) std::swap(left, right);
    return (left << 10) | (right << 5) | correction;
}

bool complete(vector<Rule> &rules, Labels available) {
    std::sort(rules.begin(), rules.end());
    rules.erase(std::unique(rules.begin(), rules.end()), rules.end());
    int first = -1;
    Labels old;
    do {
        old = available;
        for (Rule entry : rules) {
            auto left = entry >> 10, right = (entry >> 5) & 31, value = entry & 31;
            if (!(available & (Labels(1) << left)) || !(available & (Labels(1) << right))) continue;
            if (first < 0) first = static_cast<int>(value);
            unsigned change = value ^ static_cast<unsigned>(first);
            if (available & (Labels(1) << change)) continue;
            Labels before = available;
            for (unsigned i = 0; i < 32; ++i) {
                if (before & (Labels(1) << i)) available |= Labels(1) << (i ^ change);
            }
        }
    } while (available != old);
    return available == ~Labels(0);
}

int main() {
    const LocalMap map;
    Space affine;
    affine.add(~Word(0));
    for (unsigned i = 0; i < 6; ++i) affine.add(map.linear[1u << i]);
    Space target = affine;
    for (Word value : map.output) target.add(value);
    Space quadratic = affine;
    for (unsigned i = 0; i < 6; ++i) {
        for (unsigned j = 0; j < i; ++j) quadratic.add(map.linear[1u << i] & map.linear[1u << j]);
    }
    ReductionTable mod_affine(affine), mod_target(target), mod_quadratic(quadratic);
    std::map<Word, std::set<Word>> groups;
    for (unsigned l = 1; l < 64; ++l) {
        for (unsigned m = 1; m < l; ++m) {
            Word product = map.linear[l] & map.linear[m];
            groups[mod_target(product)].insert(mod_affine(product));
        }
    }
    check(!groups.contains(0) && groups.size() == 591, "incorrect first product grouping");
    std::set<Word> required;
    for (auto [l,m] : starters) required.insert(mod_affine(map.linear[l] & map.linear[m]));
    unsigned blades = 0, candidates = 0, accepted = 0, low_ambients = 0;
    for (const auto &[extra, atoms] : groups) {
        blades += atoms.size();
        Space low = target;
        low.add(extra);
        ReductionTable mod_low(low);
        Space initial = affine;
        for (Word atom : atoms) initial.add(atom);
        const auto birth_factors = initial.factors();
        std::unordered_map<Word, vector<Rule>> births;
        for (size_t i = 1; i < birth_factors.size(); ++i) {
            for (size_t j = 0; j < i; ++j) {
                Word h = birth_factors[i] & birth_factors[j];
                if (mod_quadratic(h)) births.try_emplace(mod_low(h));
            }
        }
        candidates += births.size();
        std::array basis{map.output[0], map.output[1], map.output[2], map.output[3], extra};
        std::unordered_map<Word, unsigned> label;
        for (unsigned mask = 0; mask < 32; ++mask) {
            Word value = 0;
            for (unsigned j = 0; j < 5; ++j) if ((mask >> j) & 1) value ^= basis[j];
            label.emplace(mod_affine(value), mask);
        }
        check(label.size() == 32, "dependent low coordinates");
        Labels start = 0;
        for (Word f : birth_factors) start |= Labels(1) << label.at(mod_affine(f));
        const auto factors = low.factors();
        check(factors.size() == 2048, "incomplete low factor enumeration");
        vector<unsigned> coordinates;
        for (Word f : factors) coordinates.push_back(label.at(mod_affine(f)));
        for (size_t i = 1; i < factors.size(); ++i) {
            for (size_t j = 0; j < i; ++j) {
                Word h = factors[i] & factors[j];
                Word ambient = mod_low(h);
                auto it = births.find(ambient);
                if (it == births.end()) continue;
                auto correction = label.at(mod_affine(h ^ ambient));
                it->second.push_back(rule(coordinates[i], coordinates[j], correction));
            }
        }
        unsigned found = 0;
        for (auto &[h, rules] : births) {
            if (!complete(rules, start)) continue;
            check(atoms == required, "a different first atom was possible");
            check_high(h);
            ++found;
        }
        accepted += found;
        if (found) ++low_ambients;
    }
    check(blades == 651 && candidates == 1564744 && accepted == 32 && low_ambients == 1,
          "unexpected wire ambient census");
    std::cout << blades << " blades, " << groups.size() << " candidate low ambients, "
              << candidates << " candidate high ambients\n"
              << low_ambients << " feasible low ambient; " << accepted
              << " feasible high ambients, each quartic and cubic on 12 stated slices\n";
}
