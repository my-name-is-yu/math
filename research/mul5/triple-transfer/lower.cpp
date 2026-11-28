// Check unrestricted lower-bound certificates for triples of six-input functions.
// A wire is an exact 64-bit truth table. No bound on intermediate degree, no
// input symmetry, and no flattening theorem are used in this checker.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
using Mask = unsigned;
using Words = std::vector<Word>;
using Set = std::unordered_set<Word>;

static void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<class T>
static T read(std::istream& in) {
    T value;
    check(bool(in >> value), "missing or malformed proof token");
    return value;
}

static Words sums(const Words& rows) {
    Words result{0};
    for (Word row : rows) {
        auto size = result.size();
        for (std::size_t i = 0; i < size; ++i) result.push_back(result[i] ^ row);
    }
    return result;
}

static const Words variables = [] {
    Words rows(6);
    for (unsigned x = 0; x < 64; ++x)
        for (unsigned i = 0; i < 6; ++i)
            rows[i] |= Word((x >> i) & 1) << x;
    return rows;
}();
static const Words linear = sums(variables);

static Word truth(unsigned form) {
    check(form < (1U << 15), "invalid quadratic word");
    Word table = 0;
    unsigned bit = 0;
    for (unsigned i = 0; i < 6; ++i)
        for (unsigned j = i + 1; j < 6; ++j, ++bit)
            if ((form >> bit) & 1) table ^= variables[i] & variables[j];
    return table;
}

struct Ambient {
    Words codes;
    Mask full;
    std::array<std::array<Word, 256>, 8> residues{};

    explicit Ambient(Words rows) : codes(sums(rows)), full((1U << codes.size()) - 1) {
        check(codes.size() == 8 || codes.size() == 16, "incorrect ambient dimension");
        for (Word q : rows) check((q & 1) == 0, "generators must vanish at the origin");
        rows.insert(rows.end(), variables.begin(), variables.end());
        rows.push_back(~Word(0));
        std::array<Word, 64> pivots{};
        for (Word row : rows) {
            Word v = row;
            while (v) {
                auto i = std::bit_width(v) - 1;
                if (!pivots[i]) { pivots[i] = v; break; }
                v ^= pivots[i];
            }
            check(v != 0, "dependent generators modulo affine functions");
        }
        for (unsigned b = 0; b < 8; ++b) {
            for (unsigned n = 0; n < 256; ++n) {
                Word v = Word(n) << (8 * b);
                for (int i = 63; i >= 0; --i)
                    if ((v >> i) & 1) v ^= pivots[i];
                residues[b][n] = v;
            }
        }
    }

    Word label(Word v) const {
        Word result = 0;
        for (const auto& table : residues) {
            result ^= table[v & 255];
            v >>= 8;
        }
        return result;
    }
};

struct Barrier {
    Words positive;  // W members with value zero at the origin
    Set wires;
    Words missing;
    int minimum = 64;

    Barrier(const Ambient& s, Mask mask) {
        check((mask & 1) && mask < s.full, "barrier must be proper and contain zero");
        for (unsigned i = 0; i < s.codes.size(); ++i) {
            bool inside = (mask >> i) & 1;
            if (inside)
                for (unsigned j = 0; j < s.codes.size(); ++j)
                    if ((mask >> j) & 1) check((mask >> (i ^ j)) & 1, "barrier is not linear");
            for (Word a : linear) {
                Word v = s.codes[i] ^ a;
                if (inside) {
                    positive.push_back(v);
                    wires.insert(v);
                    wires.insert(~v);
                } else {
                    missing.push_back(v);
                    missing.push_back(~v);
                    minimum = std::min({minimum, std::popcount(v), std::popcount(~v)});
                }
            }
        }
    }

    template<class Visit>
    void products(Visit visit) const {
        // Equal factors and complementing either factor change only old wires.
        for (std::size_t j = 0; j < positive.size(); ++j)
            for (std::size_t i = 0; i < j; ++i)
                visit(positive[i] & positive[j]);
    }
};

using Exits = std::unordered_map<Word, Word>;

static Exits first_exits(const Ambient& s, Mask initial, bool collect) {
    Barrier w(s, initial);
    Exits exits;
    w.products([&](Word product) {
        Word key = s.label(product);
        if (!key) check(w.wires.contains(product), "initial barrier is not closed");
        else if (collect) exits.try_emplace(key, product);
    });
    return exits;
}

static void discharge(const Ambient& s, Mask mask, Exits& remaining) {
    Barrier w(s, mask);
    Set failures;
    w.products([&](Word product) {
        Word key = s.label(product);
        if (!key) {
            check(w.wires.contains(product), "base barrier is not closed");
            return;
        }
        auto it = remaining.find(key);
        if (it != remaining.end() && !w.wires.contains(product ^ it->second)) failures.insert(key);
    });

    // After a factor shear and a possible complement, a new mixed product
    // would satisfy z=(h+v)q in S outside W, with q,v in W. Then z and z+q
    // have disjoint supports and both are outside W.
    for (Word q : w.wires) {
        if (!q || q == ~Word(0) || std::popcount(q) < 2 * w.minimum) continue;
        Set forbidden;
        for (Word z : w.missing)
            if ((z & q) == z)
                for (Word v : w.wires) forbidden.insert(z ^ (v & q));
        if (!forbidden.empty())
            for (auto [key, h] : remaining)
                if (forbidden.contains(h & q)) failures.insert(key);
    }
    std::erase_if(remaining, [&](const auto& entry) { return !failures.contains(entry.first); });
}

static void verify_one_spare(const Ambient& s, std::istream& proof) {
    Mask initial = read<Mask>(proof);
    auto remaining = first_exits(s, initial, true);
    unsigned n = read<unsigned>(proof);
    check(n <= 67, "too many proposed barriers");
    for (unsigned i = 0; i < n; ++i) {
        Mask mask = read<Mask>(proof);
        check((mask & initial) == initial, "barrier misses initial wires");
        discharge(s, mask, remaining);
    }
    check(remaining.empty(), "uncovered one-spare exit");
}

static void verify(const Words& rows, unsigned optimum, std::istream& proof) {
    Ambient s(rows);
    switch (optimum) {
    case 3: return;  // Even two gates cannot span three independent outputs.
    case 4: first_exits(s, read<Mask>(proof), false); return;
    case 5: verify_one_spare(s, proof); return;
    case 6: break;
    default: throw std::runtime_error("unexpected gate budget");
    }
    auto remaining = first_exits(s, read<Mask>(proof), true);
    unsigned count = read<unsigned>(proof);
    check(count == remaining.size(), "incorrect first-exit count");
    for (unsigned i = 0; i < count; ++i) {
        Word extra = read<Word>(proof);
        check(remaining.erase(s.label(extra)) == 1, "wrong first-exit class");
        Words extended = rows;
        extended.push_back(extra);
        verify_one_spare(Ambient(extended), proof);
    }
    check(remaining.empty(), "uncovered two-spare exit");
}

int main(int argc, char** argv) {
    try {
        check(argc == 2, "provide lower.cert and the certified circuit headers on stdin");
        std::ifstream proof(argv[1]);
        unsigned first, count = 0;
        while (std::cin >> first) {
            std::array<unsigned, 4> header{first, read<unsigned>(std::cin),
                                           read<unsigned>(std::cin), read<unsigned>(std::cin)};
            for (unsigned value : header) check(read<unsigned>(proof) == value, "wrong proof header");
            verify({truth(header[0]), truth(header[1]), truth(header[2])}, header[3], proof);
            ++count;
        }
        std::string extra;
        check(count == 144 && std::cin.eof() && !(proof >> extra), "incomplete or trailing proof data");
        std::cout << "All " << count << " unrestricted lower certificates passed.\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
