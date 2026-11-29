// Enumerate fixed-budget profiles for the six-dimensional side of P6 or P6x7.
// Bit f represents dual form f, including 0 in the input space masks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string_view>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask bit(int n) { return Mask{1} << n; }
constexpr Mask anchors = bit(1) | bit(32) | bit(63);

struct Capacity {
    Mask points;
    int max_count;
};

struct Search {
    std::array<std::vector<Capacity>, 64> containing;
    Mask duplicates;

    // 'possible' already excludes points ruled out by saturated ancestors.
    void visit(Mask selected, Mask possible, int needed) const {
        while (std::popcount(possible) >= needed) {
            int f = std::countr_zero(possible);
            Mask current = bit(f);
            possible ^= current; // In this branch every later choice is larger.
            Mask extended = selected | current;
            if (needed == 1) {
                std::cout << duplicates << ' ' << extended << '\n';
                continue;
            }
            Mask children = possible;
            for (const auto &c : containing[f]) {
                if (std::popcount(extended & c.points) == c.max_count)
                    children &= ~c.points;
            }
            visit(extended, children, needed - 1);
        }
    }

    void run(const std::vector<Capacity> &spaces, int budget) {
        Mask available = ~(anchors | bit(0));
        std::map<Mask, int> limits;
        for (const auto &c : spaces) {
            Mask relevant = c.points & available;
            int cap = c.max_count - std::popcount(c.points & anchors)
                                  - std::popcount(c.points & duplicates);
            if (cap < 0) return;
            if (std::popcount(relevant) <= cap) continue;
            auto [entry, inserted] = limits.emplace(relevant, cap);
            if (!inserted) entry->second = std::min(entry->second, cap);
        }
        for (auto [points, cap] : limits) {
            if (cap == 0) available &= ~points;
        }
        for (auto [points, cap] : limits) {
            Mask active = points & available;
            if (std::popcount(active) <= cap) continue;
            // A containing space with equal or lower capacity implies this row.
            bool implied = false;
            for (auto [other, other_cap] : limits) {
                if (points != other && (points & ~other) == 0 && other_cap <= cap) {
                    implied = true;
                    break;
                }
            }
            if (implied) continue;
            for (int f = 1; f < 64; ++f) {
                if (bit(f) & active) containing[f].push_back({active, cap});
            }
        }
        visit(0, available, budget - 3 - std::popcount(duplicates));
    }
};

int main(int argc, char **argv) {
    bool rectangle = argc == 2 && std::string_view(argv[1]) == "rectangle";
    if (argc != 1 && !rectangle) return EXIT_FAILURE;
    int budget = rectangle ? 18 : 16;
    std::vector<Capacity> spaces;
    Mask points;
    int bound;
    while (std::cin >> points >> bound) {
        if (bound < 0 || bound > budget || !(points & 1)) return EXIT_FAILURE;
        spaces.push_back({points, budget - bound});
    }
    if (!std::cin.eof() || spaces.size() != 2825) return EXIT_FAILURE;
    for (Mask duplicates = anchors;; duplicates = (duplicates - 1) & anchors) {
        if (!rectangle || duplicates == 0 || duplicates == bit(1)
            || duplicates == (bit(1) | bit(32)) || duplicates == anchors) {
            Search search{};
            search.duplicates = duplicates;
            search.run(spaces, budget);
        }
        if (duplicates == 0) break;
    }
}
