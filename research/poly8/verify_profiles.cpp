// Verify one complete profile certificate using descending enumeration and direct capacities.
// This program checks a supplied family of cardinality inequalities and the complete list
// of sets satisfying them. It does not check the tensor inequalities behind the capacities.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;

struct Capacity {
    Word subset;
    int maximum;
};

struct Certificate {
    std::array<std::vector<Capacity>, 64> relevant;
    std::set<Word> remaining_witnesses;
    Word nodes = 0, matches = 0;

    void complete(Word selected, Word available, unsigned count) {
        ++nodes;
        if (count == 0) {
            if (remaining_witnesses.erase(selected) != 1)
                throw std::runtime_error("missing candidate in the certificate");
            ++matches;
            return;
        }
        while (unsigned(std::popcount(available)) >= count) {
            const unsigned f = std::bit_width(available) - 1;
            const Word chose = Word{1} << f;
            available ^= chose;
            const Word next = selected | chose;
            Word eligible = available;
            bool valid = true;
            for (const Capacity& cap : relevant[f]) {
                const int occupancy = std::popcount(next & cap.subset);
                if (occupancy > cap.maximum) {
                    valid = false;
                    break;
                }
                if (occupancy == cap.maximum) eligible &= ~cap.subset;
            }
            if (valid) complete(next, eligible, count-1);
        }
    }
};

int main() try {
    unsigned family, count, witness_count;
    Word allowed;
    if (!(std::cin >> family >> count >> witness_count >> allowed) || family > 60)
        throw std::runtime_error("invalid profile certificate header");
    Certificate cert;
    bool inconsistent = false;
    for (unsigned i = 0; i < count; ++i) {
        Capacity cap;
        if (!(std::cin >> cap.subset >> cap.maximum) || cap.maximum > 60)
            throw std::runtime_error("invalid capacity");
        if (cap.maximum < 0) inconsistent = true;
        if (cap.maximum == 0) allowed &= ~cap.subset;
        Word choices = cap.subset;
        while (choices) {
            unsigned f = std::countr_zero(choices);
            cert.relevant[f].push_back(cap);
            choices &= choices-1;
        }
    }
    for (unsigned i = 0; i < witness_count; ++i) {
        Word selected;
        if (!(std::cin >> selected) || (selected & ~allowed)
            || unsigned(std::popcount(selected)) != family
            || !cert.remaining_witnesses.insert(selected).second)
            throw std::runtime_error("invalid or repeated candidate");
    }
    if (!inconsistent) cert.complete(0, allowed, family);
    if (!cert.remaining_witnesses.empty())
        throw std::runtime_error("certificate contains inadmissible candidates");
    std::cout << "COMPLETE nodes=" << cert.nodes << " checked_profiles=" << cert.matches << '\n';
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
