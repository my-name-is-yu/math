// Enumerate all distinct non-anchor forms under supplied upper capacities.
// The capacity data and anchor multiplicities are checked separately.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;

struct Constraint {
    Word forms;
    int left;
};

struct Search {
    std::vector<Constraint> caps;
    std::array<std::vector<unsigned>, 64> incidence;
    Word nodes = 0, limit = 0, found = 0;
    bool limited = false;

    void visit(Word chosen, Word available, unsigned remaining) {
        if (nodes == limit) {
            limited = true;
            return;
        }
        ++nodes;
        if (!remaining) {
            std::cout << "PROFILE " << chosen << '\n';
            ++found;
            return;
        }
        while (!limited && unsigned(std::popcount(available)) >= remaining) {
            unsigned next = std::countr_zero(available);
            Word bit = Word{1} << next;
            available ^= bit;
            Word allowed = available;
            for (unsigned i : incidence[next]) {
                auto& cap = caps[i];
                if (--cap.left == 0) allowed &= ~cap.forms;
            }
            visit(chosen | bit, allowed, remaining-1);
            for (unsigned i : incidence[next]) ++caps[i].left;
        }
    }
};

int main() try {
    unsigned take, count, prefix_size;
    Search search;
    if (!(std::cin >> take >> count >> search.limit >> prefix_size)
        || prefix_size > take || !search.limit)
        throw std::runtime_error("invalid profile case");
    Word chosen = 0, floor = 0;
    for (unsigned i = 0; i < prefix_size; ++i) {
        unsigned u;
        if (!(std::cin >> u) || u <= floor || u >= 63 || u == 1 || u == 32)
            throw std::runtime_error("invalid prefix");
        chosen |= Word{1} << u;
        floor = u;
    }
    Word available = ~(Word{3} | (Word{1} << 32) | (Word{1} << 63));
    available &= ~((Word{1} << (floor+1))-1);
    for (unsigned i = 0; i < count; ++i) {
        Word forms;
        int cap;
        if (!(std::cin >> forms >> cap)) throw std::runtime_error("missing capacity");
        cap -= std::popcount(forms & chosen);
        if (cap < 0) {
            std::cout << "COMPLETE nodes=0 profiles=0\n";
            return 0;
        }
        if (!cap) available &= ~forms;
        search.caps.push_back({forms, cap});
        while (forms) {
            unsigned f = std::countr_zero(forms);
            search.incidence[f].push_back(i);
            forms &= forms-1;
        }
    }
    search.visit(chosen, available, take-prefix_size);
    std::cout << (search.limited ? "LIMIT" : "COMPLETE")
              << " nodes=" << search.nodes << " profiles=" << search.found << '\n';
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
