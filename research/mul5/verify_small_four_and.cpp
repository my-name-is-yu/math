// Exhaust normalized <=4-AND spaces; --five-early also checks 5 ANDs
// with one high direction born at gate two. Other 5-AND cases are outside.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <string_view>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;

struct Basis {
    std::array<Word, 64> row{};
    int rank = 0;
    Word reduce(Word x) const {
        Word remainder = 0;
        while (x) {
            const int pivot = std::bit_width(x) - 1;
            if (row[pivot]) x ^= row[pivot];
            else {
                remainder |= Word{1} << pivot;
                x ^= Word{1} << pivot;
            }
        }
        return remainder;
    }
    bool insert(Word x) {
        x = reduce(x);
        if (!x) return false;
        row[std::bit_width(x) - 1] = x;
        ++rank;
        return true;
    }
};

std::vector<Word> span(const std::vector<Word>& rows) {
    std::vector<Word> result{0};
    for (const auto row : rows) {
        const auto size = result.size();
        for (std::size_t i = 0; i < size; ++i) result.push_back(result[i] ^ row);
    }
    return result;
}

struct Search {
    int n;
    Word high_mask = 0;
    std::vector<int> quadratic_positions;
    std::vector<Word> variables, affine_source_masks;
    std::vector<int> decomposables;
    std::vector<bool> is_decomposable;
    std::set<std::vector<Word>> checked_targets;
    std::size_t terminal_candidates = 0;

    explicit Search(int n) : n(n) {
        for (int i = 0; i < n; ++i) {
            Word var = 0, source = 0;
            for (int x = 0; x < (1 << n); ++x) {
                if ((x >> i) & 1) var |= Word{1} << x;
                else source |= Word{1} << x;
            }
            variables.push_back(var);
            affine_source_masks.push_back(source);
        }
        for (unsigned s = 0; s < (1U << n); ++s) {
            if (std::popcount(s) == 2) quadratic_positions.push_back(s);
            if (std::popcount(s) >= 3) high_mask |= Word{1} << s;
        }
        is_decomposable.resize(1 << quadratic_positions.size());
        const auto linear = span(variables);
        for (std::size_t i = 1; i < linear.size(); ++i) {
            for (std::size_t j = i + 1; j < linear.size(); ++j) {
                const int form = quadratic(mobius(linear[i] & linear[j]));
                if (!is_decomposable[form]) decomposables.push_back(form);
                is_decomposable[form] = true;
            }
        }
    }

    Word mobius(Word truth) const {
        for (int i = 0; i < n; ++i) truth ^= (truth & affine_source_masks[i]) << (1 << i);
        return truth;
    }
    int quadratic(Word anf) const {
        int form = 0;
        for (std::size_t i = 0; i < quadratic_positions.size(); ++i) {
            form |= static_cast<int>((anf >> quadratic_positions[i]) & 1) << i;
        }
        return form;
    }
    Word expand(Word form) const {
        Word anf = 0;
        for (std::size_t i = 0; i < quadratic_positions.size(); ++i) {
            anf |= ((form >> i) & 1) << quadratic_positions[i];
        }
        return anf;
    }
    int monomial(int i, int j) const {
        return quadratic(Word{1} << ((1 << i) | (1 << j)));
    }

    std::vector<int> returns(std::vector<Word> low, Word high_gate) const {
        Basis old_quad;
        auto factors = variables;
        for (const auto row : low) {
            old_quad.insert(row);
            factors.push_back(mobius(expand(row)));
        }
        factors.push_back(mobius(high_gate));
        const int high_pivot = std::bit_width(high_gate & high_mask) - 1;
        std::vector<int> result;
        std::vector<bool> seen(is_decomposable.size());
        for (const auto p : span(factors)) {
            std::array<Word, 64> image{};
            Basis gains;
            for (const auto q : factors) {
                Word out = mobius(p & q);
                if ((out >> high_pivot) & 1) out ^= high_gate;
                while (out & high_mask) {
                    const int pivot = std::bit_width(out & high_mask) - 1;
                    if (image[pivot]) out ^= image[pivot];
                    else {
                        image[pivot] = out;
                        break;
                    }
                }
                if (!(out & high_mask)) gains.insert(old_quad.reduce(quadratic(out)));
            }
            if (!gains.rank) continue;
            std::vector<Word> rows;
            for (const auto row : gains.row) if (row) rows.push_back(row);
            for (const auto z : span(rows)) {
                if (z && !seen[z]) {
                    seen[z] = true;
                    result.push_back(z);
                }
            }
        }
        return result;
    }

    bool has_four_products(const std::vector<Word>& forms) const {
        Basis inside;
        for (const auto t : forms) if (t && is_decomposable[t]) inside.insert(t);
        if (inside.rank == 3) return true;
        for (const auto extra : decomposables) {
            if (std::binary_search(forms.begin(), forms.end(), extra)) continue;
            Basis next = inside;
            for (const auto t : forms) {
                if (is_decomposable[t ^ extra]) next.insert(t ^ extra);
            }
            if (next.rank == 4) return true;
        }
        return false;
    }

    void check_target(Word d1, Word d2, Word high, Word third) {
        ++terminal_candidates;
        auto forms = span({d1, d2, third});
        std::sort(forms.begin(), forms.end());
        if (!checked_targets.insert(forms).second) return;
        if (!has_four_products(forms)) {
            std::cerr << "Gap candidate: " << n << ' ' << d1 << ' ' << d2 << ' '
                      << high << ' ' << third << '\n';
            std::exit(2);
        }
    }

    bool has_five_products(const std::vector<Word>& forms) const {
        Basis inside;
        for (const auto t : forms) if (t && is_decomposable[t]) inside.insert(t);
        if (inside.rank == 4) return true;
        for (const auto extra : decomposables) {
            if (std::binary_search(forms.begin(), forms.end(), extra)) continue;
            Basis next = inside;
            for (const auto t : forms) {
                if (is_decomposable[t ^ extra]) next.insert(t ^ extra);
            }
            if (next.rank == 5) return true;
        }
        return false;
    }

    void test_five_early() {
        const Word d = monomial(0, 1);
        const Word cubic = Word{1} << 7;
        std::unordered_set<Word> terminal_targets;
        for (const Word high : {cubic, cubic ^ expand(monomial(2, 3))}) {
            std::set<std::vector<Word>> visited_low;
            const auto after_three = returns({d}, high);
            std::size_t terminals = 0;
            for (const auto q : after_three) {
                for (const auto r : returns({d, Word(q)}, high)) {
                    auto middle = span({d, Word(q), Word(r)});
                    std::sort(middle.begin(), middle.end());
                    if (!visited_low.insert(middle).second) continue;
                    for (const auto added : returns({d, Word(q), Word(r)}, high)) {
                        ++terminals;
                        auto forms = span({d, Word(q), Word(r), Word(added)});
                        std::sort(forms.begin(), forms.end());
                        // In sorted numerical order, indices 1, 2, 4 and 8
                        // select the successive least independent vectors.
                        // Each quadratic vector is 15 bits in six inputs.
                        const Word key = forms[1] | (forms[2] << 15) |
                                         (forms[4] << 30) | (forms[8] << 45);
                        if (!terminal_targets.insert(key).second) continue;
                        if (!has_five_products(forms)) {
                            std::cerr << "Gap candidate, 5 AND: " << n << ' ' << high
                                      << ' ' << d << ' ' << q << ' ' << r << ' ' << added << '\n';
                            std::exit(2);
                        }
                    }
                }
            }
            std::cout << "high at gate 2, seed=" << high << ": " << after_three.size()
                      << " first returns, " << visited_low.size() << " distinct next spaces, "
                      << terminals << " terminal occurrences, " << terminal_targets.size()
                      << " cumulative distinct targets" << std::endl;
        }
    }

    void negative_control() const {
        if (n != 6) return;
        std::vector<Word> field_basis(3, 0);
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                int term = 1 << (i + j);
                for (int degree = 4; degree >= 3; --degree) {
                    if ((term >> degree) & 1) term ^= 0b1011 << (degree - 3);
                }
                for (int k = 0; k < 3; ++k) {
                    if ((term >> k) & 1) field_basis[k] ^= monomial(i, 3 + j);
                }
            }
        }
        auto field = span(field_basis);
        std::sort(field.begin(), field.end());
        if (has_four_products(field)) std::abort();
    }

    void test_gate_two() {
        const Word d = monomial(0, 1);
        const Word cubic = Word{1} << 7;
        for (const Word g : {cubic, cubic ^ expand(monomial(2, 3))}) {
            const auto next = returns({d}, g);
            for (const auto middle : next) {
                for (const auto last : returns({d, Word(middle)}, g)) check_target(d, middle, g, last);
            }
            std::cout << "high at gate 2, g=" << g << ": " << next.size()
                      << " third-gate directions\n" << std::flush;
        }
    }

    void test_gate_three() {
        const Word d1 = monomial(0, 1);
        for (const Word d2 : {monomial(0, 2), monomial(2, 3)}) {
            Basis low;
            low.insert(d1);
            low.insert(d2);
            auto source = variables;
            source.push_back(mobius(expand(d1)));
            source.push_back(mobius(expand(d2)));
            const auto factors = span(source);
            std::unordered_set<Word> gates;
            for (std::size_t i = 1; i < factors.size(); ++i) {
                for (std::size_t j = i + 1; j < factors.size(); ++j) {
                    const auto product = mobius(factors[i] & factors[j]);
                    const Word high = product & high_mask;
                    if (high) gates.insert(high | expand(low.reduce(quadratic(product))));
                }
            }
            for (const auto gate : gates) {
                for (const auto last : returns({d1, d2}, gate)) check_target(d1, d2, gate, last);
            }
            std::cout << "high at gate 3, d2=" << d2 << ": " << gates.size()
                      << " third-gate high states\n" << std::flush;
        }
    }
};

int main(int argc, char** argv) {
    const int n = argc >= 2 ? std::atoi(argv[1]) : 6;
    if (n < 4 || n > 6) return 1;
    Search search(n);
    if (argc == 3 && std::string_view(argv[2]) == "--five-early") {
        search.test_five_early();
        return 0;
    }
    search.negative_control();
    search.test_gate_two();
    search.test_gate_three();
    std::cout << "n=" << n << ": " << search.terminal_candidates << " terminal occurrences, "
              << search.checked_targets.size() << " distinct targets, all with <=4 affine products\n";
}
