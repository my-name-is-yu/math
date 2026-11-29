// Exhaustive check of two quadratic operands A,B for the anchored shift
// x0*B+x1*A having zero cubic part. Monomials are squarefree.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using Word = std::uint64_t;

void require(bool ok) {
    if (!ok) std::abort();
}

template <size_t N>
bool insert(std::array<Word, N>& pivots, Word value) {
    while (value) {
        const int pivot = std::bit_width(value) - 1;
        if (!pivots[pivot]) {
            pivots[pivot] = value;
            return true;
        }
        value ^= pivots[pivot];
    }
    return false;
}

struct Column {
    std::array<Word, 16> cubic{};
    std::array<Word, 16> polar{};
    Word pair = 0;
};

int main() {
    std::vector<unsigned> pairs;
    std::array<int, 256> tripleBit{};
    int nextTriple = 0;
    for (unsigned m = 0; m < 256; ++m) {
        if (std::popcount(m) == 2) pairs.push_back(m);
        if (std::popcount(m) == 3) tripleBit[m] = nextTriple++;
    }
    require(pairs.size() == 28 && nextTriple == 56);

    // Each input column describes one coefficient of A or B.  Its image is
    // the cubic part of x1*A+x0*B.  Tracking column operations recovers the
    // entire kernel of that particular linear condition.
    std::array<Word, 56> pivot{}, preimage{};
    std::vector<Word> kernel;
    for (unsigned j = 0; j < 56; ++j) {
        unsigned m = pairs[j % 28], shift = (j < 28 ? 2 : 1);
        Word image = (m & shift) ? 0 : Word{1} << tripleBit[m | shift];
        Word relation = Word{1} << j;
        while (image) {
            int bit = std::bit_width(image) - 1;
            if (!pivot[bit]) {
                pivot[bit] = image;
                preimage[bit] = relation;
                break;
            }
            image ^= pivot[bit];
            relation ^= preimage[bit];
        }
        if (!image) kernel.push_back(relation);
    }
    require(kernel.size() == 20);
    std::vector<Column> toggles;
    for (auto vector : kernel) {
        Column c;
        c.pair = vector;
        for (unsigned j = 0; j < 56; ++j) {
            if (!(vector >> j & 1)) continue;
            unsigned m = pairs[j % 28], offset = j < 28 ? 0 : 8;
            for (unsigned i = 0; i < 8; ++i) {
                const unsigned unit = 1 << i;
                if (m & unit) c.polar[offset+i] ^= m ^ unit;
                else c.cubic[offset+i] ^= Word{1} << tripleBit[m | unit];
            }
        }
        toggles.push_back(c);
    }

    std::map<std::pair<unsigned, unsigned>, unsigned> census;
    Column state;
    unsigned dependent = 1; // Zero pair begins the Gray-code sequence.
    for (unsigned n = 1; n < (1U << 20); ++n) {
        const auto& flip = toggles[std::countr_zero(n)];
        state.pair ^= flip.pair;
        for (unsigned i = 0; i < 16; ++i) {
            state.cubic[i] ^= flip.cubic[i];
            state.polar[i] ^= flip.polar[i];
        }
        require(state.cubic[1] == state.cubic[8]);
        auto a = state.pair & ((Word{1} << 28) - 1), b = state.pair >> 28;
        if (!a || !b || a == b) {
            ++dependent;
            continue;
        }
        std::array<Word, 56> cubicPivots{};
        std::array<Word, 8> polarPivots{};
        unsigned image = 0, support = 0;
        for (unsigned i = 0; i < 16; ++i) {
            image += insert(cubicPivots, state.cubic[i]);
            support += insert(polarPivots, state.polar[i]);
        }
        ++census[{support, 16-image}];
    }
    require(dependent == 382);
    const std::map<std::pair<unsigned, unsigned>, unsigned> expected{
        {{3, 5}, 1386}, {{4, 4}, 109368}, {{5, 1}, 937440}
    };
    require(census == expected);
    std::cout << "Dependent ordered pairs: " << dependent << '\n';
    for (const auto& [key, count] : census)
        std::cout << "Joint support " << key.first << ", shift kernel "
                  << key.second << ": " << count << '\n';
}
