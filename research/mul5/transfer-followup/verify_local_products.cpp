#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Shadow = std::uint32_t;

// Bit s is the ANF coefficient of the monomial with variable support s.
struct ProductColumn {
    Word higher;
    Shadow second_and_product;  // q(g) in low 15 bits, q(fg) in next 15
};

int main() {
    std::array<unsigned, 64> pair_bit{};
    std::vector<unsigned> monomials;
    unsigned pair_count = 0;
    for (unsigned support=1; support<64; ++support) {
        int degree=__builtin_popcount(support);
        if (degree<=2) monomials.push_back(support);
        if (degree==2) pair_bit[support]=1u<<pair_count++;
    }

    if (monomials.size() != 21 || pair_count != 15) return 1;

    // All possible quadratic parts of an affine product, including zero.
    std::array<bool, 1u<<15> simple{};
    for (unsigned a=0; a<64; ++a) for (unsigned b=0; b<64; ++b) {
        Shadow shadow=0;
        for (unsigned i=0; i<6; ++i) if ((a>>i)&1)
            for (unsigned j=0; j<6; ++j) if ((b>>j)&1)
                shadow ^= pair_bit[(1u<<i)|(1u<<j)];
        simple[shadow]=true;
    }

    if (std::count(simple.begin(), simple.end(), true) != 652) return 1;

    // Toggling a monomial of f updates the 21 columns of g -> fg additively.
    std::array<std::array<ProductColumn, 21>, 21> updates{};
    std::array<ProductColumn, 21> columns{};
    for (unsigned j=0; j<21; ++j) {
        columns[j].second_and_product=pair_bit[monomials[j]];
        for (unsigned i=0; i<21; ++i) {
            unsigned support=monomials[i]|monomials[j];
            updates[i][j] = {
                __builtin_popcount(support)>2 ? Word(1)<<support : 0,
                pair_bit[support]<<15
            };
        }
    }

    Word pair_total=0;
    std::array<Word, 22> histogram{};
    Shadow first_shadow=0;
    for (unsigned first=0; first<(1u<<21); ++first) {
        if (first) {
            unsigned toggle=__builtin_ctz(first);  // binary-reflected Gray code
            first_shadow ^= pair_bit[monomials[toggle]];
            for (unsigned j=0; j<21; ++j) {
                columns[j].higher ^= updates[toggle][j].higher;
                columns[j].second_and_product ^= updates[toggle][j].second_and_product;
            }
        }
        // Column elimination gives one kernel generator for every nonpivot
        // source column. Carry quadratic parts through the same XOR operations.
        std::array<ProductColumn, 64> pivots{};
        std::array<Shadow,21> kernel{};
        unsigned dimension=0;
        for (ProductColumn column : columns) {
            while (column.higher) {
                unsigned lead=63-__builtin_clzll(column.higher);
                if (!pivots[lead].higher) break;
                column.higher ^= pivots[lead].higher;
                column.second_and_product ^= pivots[lead].second_and_product;
            }
            if (column.higher) pivots[63-__builtin_clzll(column.higher)] = column;
            else kernel[dimension++]=column.second_and_product;
        }
        ++histogram[dimension];
        unsigned n=1u<<dimension;
        pair_total += n;
        Shadow pair=0;
        for (unsigned g=0; g<n; ++g) {
            if (g) pair ^= kernel[__builtin_ctz(g)];
            Shadow second_shadow=pair & ((1u<<15)-1), product_shadow=pair>>15;
            if (!simple[product_shadow] && !simple[product_shadow^first_shadow]
                    && !simple[product_shadow^second_shadow]
                    && !simple[product_shadow^first_shadow^second_shadow]) {
                std::cerr<<"Counterexample at first index "<<first<<" and kernel index "<<g<<"\n";
                return 1;
            }
        }
    }
    std::array<Word, 22> expected{};
    expected[1] = 1763776;
    expected[5] = 330708;
    expected[11] = 2667;
    expected[21] = 1;
    if (histogram != expected || pair_total != 21669376) {
        std::cerr << "The quadratic-output pair census changed.\n";
        return 1;
    }
    for (unsigned d=0; d<histogram.size(); ++d)
        if (histogram[d]) std::cout<<"kernel dim "<<d<<": "<<histogram[d]<<" first factors\n";
    std::cout<<"All "<<pair_total<<" ordered (zero-constant) quadratic-output pairs pass.\n";
}
