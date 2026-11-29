// Independent finite check from RANK.md, using only the proposed domain/bound
// pairs as data. Packed matrix bit (i*w+j) is the coefficient at row i, col j.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;

struct Basis {
    std::array<Word, 64> pivot{};
    int rank = 0;

    Word remainder(Word x) const {
        // Skipping (rather than stopping at) free coordinates gives the
        // unique representative with zeros in every pivot position.
        Word pending = x;
        while (pending) {
            int i = std::bit_width(pending) - 1;
            if (pivot[i]) x ^= pivot[i];
            pending = x & ((Word(1) << i) - 1);
        }
        return x;
    }

    void add(Word x) {
        x = remainder(x);
        if (x) {
            pivot[std::bit_width(x) - 1] = x;
            ++rank;
        }
    }
};

struct Problem {
    int matrix_bits;
    Basis target;
    std::vector<Word> products;

    Problem(const std::vector<int>& polys, int right_width)
        : matrix_bits(int(polys.size()) * right_width) {
        if (polys.empty() || polys.size() > 7 || right_width < 1 ||
            right_width > 7 || matrix_bits > 63)
            throw std::runtime_error("unsupported dimensions");
        Basis domain;
        for (int p : polys) domain.add(p);
        if (domain.rank != int(polys.size())) throw std::runtime_error("dependent domain rows");

        // Read off each output slice directly from p_i(x) times x^j.
        std::array<Word, 13> slice{};
        for (int i = 0; i < int(polys.size()); ++i) {
            for (int j = 0; j < right_width; ++j) {
                int coefficient = polys[i] << j;
                while (coefficient) {
                    slice.at(std::countr_zero(unsigned(coefficient))) |=
                        Word(1) << (i * right_width + j);
                    coefficient &= coefficient - 1;
                }
            }
        }
        for (Word m : slice) target.add(m);
        for (int left = 1; left < (1 << polys.size()); ++left) {
            for (int right = 1; right < (1 << right_width); ++right) {
                Word matrix = 0;
                for (int i = 0; i < int(polys.size()); ++i)
                    if ((left >> i) & 1) matrix |= Word(right) << (i * right_width);
                products.push_back(matrix);
            }
        }
    }
};

struct Fiber {
    Word label;
    int gain;
    std::vector<Word> matrices;
};

class FlatCheck {
    const Problem& p;
    const int budget;
    const int extra;
    Basis zero;
    std::vector<Fiber> occupied;
    std::unordered_map<Word, int> index;

    bool complete(const std::vector<Word>& span, int next, int available_rank) const {
        const int width = int(span.size());
        const int flat_size = 1 << extra;
        for (int i = next; i < int(occupied.size()); ++i) {
            const auto& outside = occupied[i];
            // All points outside this prefix span in a greedy completion
            // weigh at most the heaviest unselected occupied direction.
            if (available_rank + (flat_size - width) * outside.gain < budget) break;
            if (std::find(span.begin(), span.end(), outside.label) != span.end()) continue;

            std::vector<Word> extended = span;
            int max_rank = available_rank;
            bool earlier_direction = false;
            for (Word old : span) {
                Word label = old ^ outside.label;
                extended.push_back(label);
                auto found = index.find(label);
                if (found == index.end()) continue;
                if (found->second < i) { earlier_direction = true; break; }
                max_rank += occupied[found->second].gain;
            }
            if (earlier_direction) continue;
            if (max_rank + (flat_size - 2*width) * outside.gain < budget) continue;

            if (2*width == flat_size) {
                // The points project onto this full extra-dimensional flat.
                // Dimension budget is therefore equivalent to containing H.
                Basis actual = zero;
                for (Word q : extended) {
                    auto found = index.find(q);
                    if (found != index.end())
                        for (Word m : occupied[found->second].matrices) actual.add(m);
                }
                if (actual.rank == budget) return true;
            } else if (complete(extended, i + 1, max_rank)) {
                return true;
            }
        }
        return false;
    }

public:
    FlatCheck(const Problem& problem, int r)
        : p(problem), budget(r), extra(budget - p.target.rank) {}

    bool feasible() {
        if (extra < 0) return false;
        if (budget >= p.matrix_bits) return true;
        if (extra > 3) throw std::runtime_error("certificate needs a larger flat");
        std::map<Word, std::vector<Word>> groups;
        for (Word m : p.products) {
            Word q = p.target.remainder(m);
            if (!q) zero.add(m);
            else groups[q].push_back(m);
        }
        if (extra == 0) return zero.rank == budget;
        for (auto& [q, matrices] : groups) {
            Basis with_fiber = zero;
            for (Word m : matrices) with_fiber.add(m);
            occupied.push_back({q, with_fiber.rank - zero.rank, std::move(matrices)});
        }
        std::sort(occupied.begin(), occupied.end(), [](const Fiber& a, const Fiber& b) {
            if (a.gain == b.gain) return a.label < b.label;
            return a.gain > b.gain;
        });
        for (int i = 0; i < int(occupied.size()); ++i) index[occupied[i].label] = i;
        return complete({0}, 0, zero.rank);
    }
};

static void controls() {
    // Direct minimum over all 2^9 subsets for every two-plane in F2[x]_<3,
    // right width two. This includes feasible and infeasible budgets.
    int tests = 0;
    for (int a = 1; a < 8; ++a) for (int b = a+1; b < 8; ++b) {
        if ((a^b) < b) continue;
        Problem p({a,b}, 2);
        int best = p.matrix_bits;
        for (int s = 0; s < (1 << p.products.size()); ++s) {
            int count = std::popcount(unsigned(s));
            if (count >= best) continue;
            Basis generated;
            for (int j = 0; j < int(p.products.size()); ++j)
                if ((s >> j) & 1) generated.add(p.products[j]);
            bool covers = true;
            for (Word row : p.target.pivot) if (generated.remainder(row)) covers = false;
            if (covers) best = count;
        }
        for (int r = 0; r <= p.matrix_bits; ++r) {
            if (FlatCheck(p,r).feasible() != (r >= best))
                throw std::runtime_error("failed small exhaustive control");
            ++tests;
        }
    }
    // The minimum number of rank-one matrices spanning I_k is exactly k.
    // These controls force successful terminal checks at flat dimensions
    // 1, 2 and 3, the same dimensions used in the large certificates.
    for (int k = 2; k <= 4; ++k) {
        std::vector<int> coordinate_basis;
        for (int i = 0; i < k; ++i) coordinate_basis.push_back(1 << i);
        Problem p(coordinate_basis, k);
        p.target = Basis{};
        Word diagonal = 0;
        for (int i = 0; i < k; ++i) diagonal |= Word(1) << ((k+1)*i);
        p.target.add(diagonal);
        for (int r = 1; r <= k; ++r) {
            if (FlatCheck(p,r).feasible() != (r == k))
                throw std::runtime_error("failed identity-matrix control");
            ++tests;
        }
    }
    std::cout << "Small exhaustive and matrix-rank controls: " << tests << '\n';
}

static void verify_file(const std::string& path, bool seven) {
    std::ifstream input(path);
    if (!input) throw std::runtime_error("cannot open " + path);
    std::set<std::vector<int>> domains;
    std::map<int,int> counts;
    std::string row;
    while (std::getline(input,row)) {
        if (row.empty() || row[0] == '#') continue;
        std::istringstream record(row);
        if (seven) {
            std::string rule;
            record >> rule;
            if (rule == "profiles") continue;
            if (rule != "quotient") throw std::runtime_error("unknown rule: " + row);
        }
        int bound;
        char separator;
        if (!(record >> bound >> separator) || separator != '|')
            throw std::runtime_error("invalid bound: " + row);
        std::vector<int> basis;
        std::vector<int> elements{0};
        int p;
        while (record >> std::hex >> p) {
            if (p <= 0 || p >= (seven ? 128 : 64)) throw std::runtime_error("bad domain: " + row);
            basis.push_back(p);
            int old = elements.size();
            for (int i = 0; i < old; ++i) elements.push_back(elements[i] ^ p);
        }
        std::sort(elements.begin(), elements.end());
        if (!record.eof() || !domains.insert(elements).second) throw std::runtime_error("bad record: " + row);
        Problem problem(basis, 7);
        if (FlatCheck(problem, bound - 1).feasible())
            throw std::runtime_error("refuted lower bound: " + row);
        ++counts[bound - 1 - problem.target.rank];
    }
    if (domains.size() != (seven ? 1172U : 67U)) throw std::runtime_error("missing domains");
    std::cout << path << ": " << domains.size() << " certified lower bounds; quotient dimensions";
    for (auto [dim,n] : counts) std::cout << " " << dim << "=" << n;
    std::cout << std::endl;
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("usage: flats rect67-quotients.txt rank7-sum-restrictions.txt");
        controls();
        verify_file(argv[1], false);
        verify_file(argv[2], true);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
