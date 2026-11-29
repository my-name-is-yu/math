// Checks all candidate minima against a supplied table using independent RREF and kernel enumeration.
// It verifies coverage of dimensions 3 and 4. The reduction to those dimensions is written in FIELDS.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <vector>

using Masks = std::vector<int>;
constexpr int w = 22;

Masks products() {
    Masks atoms;
    for (int a = 1; a < 4; ++a)
        for (int b = 1; b < 4; ++b)
            for (int c = 1; c < 4; ++c) {
                const int ab = (a & 1 ? b : 0) + (a & 2 ? b * 4 : 0);
                int abc = 0;
                for (int pair = 0; pair < 4; ++pair)
                    if ((ab >> pair) & 1) abc += c << (2 * pair);
                atoms.push_back(abc);
            }
    std::sort(atoms.begin(), atoms.end());
    assert(atoms.size() == 27 && std::adjacent_find(atoms.begin(), atoms.end()) == atoms.end());
    return atoms;
}

std::array<int, 256> right_ranks(const Masks& atoms) {
    std::array<int, 256> rank{};
    rank.fill(8);
    rank[0] = 0;
    for (int pure : atoms) {
        const auto previous = rank;
        for (int value = 0; value < 256; ++value)
            rank[value] = std::min(previous[value], previous[value ^ pure] + 1);
    }
    return rank;
}

Masks sums(const Masks& elements) {
    Masks sum(1, 0);
    for (int element : elements) {
        const auto old = sum.size();
        for (std::size_t i = 0; i < old; ++i)
            sum.push_back(sum[i] ^ element);
    }
    return sum;
}

struct Result {
    int all = 0;
    int containing_w = 0;
    std::uint64_t assignments = 0;
    int minimum = 32;
    std::map<int, int> atoms;
};

void check(const Masks& space, const Masks& atoms, const std::array<int, 256>& rank,
           Result& result, int d, std::map<Masks, int>& certificate) {
    ++result.all;
    if (std::find(space.begin(), space.end(), w) == space.end())
        return;
    ++result.containing_w;
    Masks available;
    for (int pure : atoms)
        if (std::find(space.begin(), space.end(), pure) != space.end())
            available.push_back(pure);
    const Masks left_sums = sums(available);
    int particular = -1;
    Masks kernel, kernel_span{0};
    int zero_count = 0;
    for (std::size_t i = 0; i < left_sums.size(); ++i) {
        if (left_sums[i] == w && particular < 0)
            particular = static_cast<int>(i);
        if (left_sums[i] != 0) continue;
        ++zero_count;
        if (std::find(kernel_span.begin(), kernel_span.end(), i) != kernel_span.end())
            continue;
        kernel.push_back(static_cast<int>(i));
        kernel_span = sums(kernel);
    }
    assert(zero_count == static_cast<int>(kernel_span.size()));
    if (left_sums.size() != space.size() * kernel_span.size())
        return;
    assert(particular >= 0);
    const int n = static_cast<int>(available.size());
    const int nullity = static_cast<int>(kernel.size());
    assert(nullity == n - d && nullity <= 3);
    ++result.atoms[n];
    const int assigns = 1 << (8 * nullity);
    result.assignments += assigns;
    std::array<int, 8> relation{};
    for (int i = 0; i < n; ++i)
        for (int k = 0; k < nullity; ++k)
            if ((kernel[k] >> i) & 1) relation[i] |= 1 << k;
    int minimum = 32;
    for (int data = 0; data < assigns; ++data) {
        std::array<int, 8> combinations{};
        for (int k = 0; k < nullity; ++k) {
            const int right = (data >> (8*k)) & 255;
            for (int low = 0; low < (1 << k); ++low)
                combinations[low + (1 << k)] = combinations[low] ^ right;
        }
        int cost = 0;
        for (int i = 0; i < n; ++i) {
            const int y = combinations[relation[i]] ^ ((particular >> i & 1) ? w : 0);
            cost += rank[y];
        }
        minimum = std::min(minimum, cost);
    }
    auto key = space;
    std::sort(key.begin(), key.end());
    const auto row = certificate.find(key);
    assert(row != certificate.end() && row->second == minimum);
    certificate.erase(row);
    result.minimum = std::min(result.minimum, minimum);
}

std::uint64_t gaussian_binomial(int n, int d) {
    std::uint64_t numerator = 1, denominator = 1;
    for (int i = 0; i < d; ++i) {
        numerator *= (1u << (n - i)) - 1;
        denominator *= (1u << (d - i)) - 1;
    }
    assert(numerator % denominator == 0);
    return numerator / denominator;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    std::ifstream table(argv[1]);
    assert(table);
    std::map<Masks, int> certificate;
    for (int dimension, cost; table >> dimension;) {
        assert((dimension == 3 || dimension == 4) && (table >> cost));
        Masks space(1 << dimension);
        for (int& value : space) assert(table >> value);
        assert(std::is_sorted(space.begin(), space.end()));
        assert(certificate.emplace(space, cost).second);
    }
    assert(table.eof() && certificate.size() == 158);
    const auto atoms = products();
    const auto rank = right_ranks(atoms);
    std::map<int, int> histogram;
    for (int r : rank) ++histogram[r];
    assert(rank[w] == 3);
    for (const auto& [r, count] : histogram)
        std::cout << "right rank " << r << ": " << count << '\n';
    for (int d : {3, 4}) {
        Result result;
        for (unsigned pivots = 0; pivots < 256; ++pivots) {
            if (std::popcount(pivots) != d) continue;
            Masks pivot_columns;
            for (int j = 0; j < 8; ++j)
                if ((pivots >> j) & 1) pivot_columns.push_back(j);
            std::vector<std::pair<int, int>> cells;
            for (int i = 0; i < d; ++i)
                for (int j = pivot_columns[i] + 1; j < 8; ++j)
                    if (!((pivots >> j) & 1)) cells.emplace_back(i, j);
            for (int entries = 0; entries < (1 << cells.size()); ++entries) {
                Masks rref;
                for (int col : pivot_columns) rref.push_back(1 << col);
                for (std::size_t t = 0; t < cells.size(); ++t)
                    if ((entries >> t) & 1) rref[cells[t].first] ^= 1 << cells[t].second;
                check(sums(rref), atoms, rank, result, d, certificate);
            }
        }
        assert(result.minimum == 9);
        assert(static_cast<std::uint64_t>(result.all) == gaussian_binomial(8, d));
        assert(static_cast<std::uint64_t>(result.containing_w) == gaussian_binomial(7, d - 1));
        assert(result.assignments == static_cast<std::uint64_t>(d == 3 ? 10 : 17571433));
        std::cout << "dimension " << d << ", all " << result.all
          << ", containing W " << result.containing_w
          << ", assignments " << result.assignments << ", min " << result.minimum
          << ", pure counts:";
        for (const auto& [n, count] : result.atoms)
            std::cout << ' ' << n << ':' << count;
        std::cout << '\n';
    }
    assert(certificate.empty());
    std::cout << "All 158 minima checked, including RREF coverage.\n";
}
