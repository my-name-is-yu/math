// Read rows: P Q r s1 ... sr. Write extra blade words, in lexicographic
// coordinate-pair order on six inputs. Each shift is encoded as 16*l + m.
#include <array>
#include <bit>
#include <cstddef>
#include <iostream>
#include <optional>
#include <set>
#include <stdexcept>
#include <vector>

namespace {

constexpr int inputs = 6;
constexpr int words = inputs * (inputs - 1) / 2;

struct Basis {
    std::array<int, words> rows{};
    int rank = 0;

    int reduce(int value) const {
        for (int bit = words - 1; bit >= 0; --bit)
            if ((value >> bit) & 1) value ^= rows[bit];
        return value;
    }

    bool add(int value) {
        value = reduce(value);
        if (!value) return false;
        rows[std::bit_width(static_cast<unsigned>(value)) - 1] = value;
        ++rank;
        return true;
    }
};

int parity(int bits) {
    return std::popcount(static_cast<unsigned>(bits)) % 2;
}

int evaluate_core(int coefficients, int input) {
    int result = 0, bit = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j, ++bit)
            result ^= (coefficients >> bit) & (input >> i) & (input >> j) & 1;
    return result;
}

template <class Function>
int quadratic_word(Function value) {
    std::array<int, 1 << inputs> coefficients{};
    for (int x = 0; x < (1 << inputs); ++x) coefficients[x] = value(x);
    for (int bit = 0; bit < inputs; ++bit)
        for (int x = 0; x < (1 << inputs); ++x)
            if ((x >> bit) & 1) coefficients[x] ^= coefficients[x ^ (1 << bit)];
    for (int x = 0; x < (1 << inputs); ++x)
        if (std::popcount(static_cast<unsigned>(x)) > 2 && coefficients[x])
            throw std::runtime_error("requested shift has a nonzero higher-degree term");
    int result = 0, bit = 0;
    for (int i = 0; i < inputs; ++i)
        for (int j = i + 1; j < inputs; ++j, ++bit)
            result |= coefficients[(1 << i) | (1 << j)] << bit;
    return result;
}

std::set<int> blades() {
    std::set<int> distinct;
    for (int a = 1; a < (1 << inputs); ++a) {
        for (int b = 1; b < a; ++b) {
            distinct.insert(quadratic_word([=](int x) {
                return parity(a & x) & parity(b & x);
            }));
        }
    }
    return distinct;
}

std::optional<std::vector<int>> cover(int p, int q, const std::vector<int>& shifts,
                                      const std::set<int>& all_blades) {
    Basis supplied;
    supplied.add(quadratic_word([=](int x) { return evaluate_core(p, x); }));
    supplied.add(quadratic_word([=](int x) { return evaluate_core(q, x); }));
    if (supplied.rank != 2) throw std::runtime_error("core words must be independent");

    Basis target = supplied;
    for (int shift : shifts) {
        int left = shift >> 4, right = shift & 15;
        target.add(quadratic_word([=](int x) {
            int u = evaluate_core(p, x) ^ ((x >> 4) & 1);
            int v = evaluate_core(q, x) ^ ((x >> 5) & 1);
            return (u & v) ^ ((u ^ parity(left & x)) & (v ^ parity(right & x)));
        }));
    }

    // Quotient by the actual target rank. Repeated or dependent returns need
    // no extra direction. The nonpivot bits give coordinates in this quotient.
    std::vector<int> free_bits;
    for (int i = 0; i < words; ++i)
        if (!target.rows[i]) free_bits.push_back(i);
    const int labels = 1 << free_bits.size();
    std::vector<std::vector<int>> buckets(labels);
    for (int blade : all_blades) {
        int residue = target.reduce(blade);
        int label = 0;
        for (std::size_t i = 0; i < free_bits.size(); ++i)
            label |= ((residue >> free_bits[i]) & 1) << i;
        buckets[label].push_back(blade);
    }

    auto extract = [&](int a, int b) {
        std::vector<int> selected;
        Basis span = supplied;
        for (int label : {0, a, b, a ^ b})
            for (int blade : buckets[label])
                if (span.add(blade)) selected.push_back(blade);
        return selected;
    };

    // An ambient is the preimage of zero, a line or a plane. Equality of
    // ranks means the supplied words and all its blades span that ambient.
    Basis zero = supplied;
    for (int blade : buckets[0]) zero.add(blade);
    if (zero.rank == target.rank) return extract(0, 0);
    for (int a = 1; a < labels; ++a) {
        if (buckets[a].empty()) continue;
        Basis line = zero;
        for (int blade : buckets[a]) line.add(blade);
        if (line.rank == target.rank + 1) return extract(a, 0);

        for (int b = a + 1; b < labels; ++b) {
            int c = a ^ b;
            if (buckets[b].empty()) continue;
            // Two occupied labels generate the plane. If all three are
            // occupied, visit only its two smallest labels as generators.
            if (!buckets[c].empty() && c < b) continue;
            if (line.rank + static_cast<int>(buckets[b].size() + buckets[c].size())
                < target.rank + 2) continue;
            Basis plane = line;
            for (int blade : buckets[b]) plane.add(blade);
            for (int blade : buckets[c]) plane.add(blade);
            if (plane.rank == target.rank + 2) return extract(a, b);
        }
    }
    return std::nullopt;
}

} // namespace

int main() {
    try {
        const std::set<int> all_blades = blades();
        int p, q, count;
        while (std::cin >> p) {
            if (!(std::cin >> q >> count) || p < 0 || p >= 64 || q < 0 || q >= 64 ||
                count < 0 || count > 256)
                throw std::runtime_error("invalid request header");
            std::vector<int> shifts(count);
            for (int& shift : shifts)
                if (!(std::cin >> shift) || shift < 0 || shift >= 256)
                    throw std::runtime_error("invalid shift");
            auto result = cover(p, q, shifts, all_blades);
            if (!result) throw std::runtime_error("no spanning ambient found within two quotient dimensions");
            for (std::size_t i = 0; i < result->size(); ++i) {
                if (i) std::cout << ' ';
                std::cout << (*result)[i];
            }
            std::cout << '\n';
        }
        if (!std::cin.eof()) throw std::runtime_error("invalid input");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
