// Catalogue all four-slot left multisets, or check five products from a supplied pool.
// This computes only bounds from killing shared slots with local sections.
// The Python checkers verify coverage and the residual of the surviving five-slot case.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Signature = std::array<std::uint32_t, 6>;
using Places = std::array<unsigned, 128>;

template<std::size_t Q>
Signature killable(const std::array<int,Q>& forms, const Places& place) {
    std::array<int, 1U << Q> sum{};
    std::array<unsigned, 1U << Q> intersection{};
    Signature possible{};
    for (unsigned slots = 0; slots < sum.size(); ++slots) {
        if (slots) {
            sum[slots] = sum[slots & (slots-1)] ^ forms[std::countr_zero(slots)];
            intersection[slots] = place[sum[slots]];
            // Every proper subsum belongs to one of these immediate submasks.
            for (unsigned bit = slots; bit; bit &= bit-1)
                intersection[slots] |= intersection[slots ^ (bit & -bit)];
        }
        for (unsigned i = 0; i < possible.size(); ++i)
            if (!(intersection[slots] >> i & 1U)) possible[i] |= std::uint32_t{1} << slots;
    }
    return possible;
}

void catalogue(const Places& place) {
    std::map<Signature, unsigned> frequencies;
    unsigned inspected = 0, retained = 0;
    std::array<unsigned, 1U << 16> survivors{};
    for (unsigned key = 1; key < survivors.size(); ++key) {
        int best = 0;
        for (unsigned bits = key; bits; bits &= bits-1)
            best = std::max(best,std::popcount(static_cast<unsigned>(std::countr_zero(bits))));
        survivors[key] = 4-best;
    }
    for (int a = 1; a < 128; ++a)
    for (int b = a; b < 128; ++b)
    for (int c = b; c < 128; ++c)
    for (int d = c; d < 128; ++d) {
        auto possible = killable(std::array{a,b,c,d},place);
        unsigned remaining = 0;
        for (auto key : possible) remaining += survivors[key];
        ++inspected;
        if (remaining >= 5) {
            ++frequencies[possible];
            ++retained;
        }
    }
    std::cout << inspected << ' ' << retained << ' ' << frequencies.size() << '\n';
    for (const auto& [signature,count] : frequencies) {
        for (auto mask : signature) std::cout << mask << ' ';
        std::cout << count << '\n';
    }
}

int remaining5(std::uint32_t left, std::uint32_t right) {
    if ((left | right) >> 31) return 0;
    int best = 5;
    for (auto l = left; l; l &= l-1)
        for (auto r = right; r; r &= r-1) {
            unsigned removed = std::countr_zero(l) | std::countr_zero(r);
            best = std::min(best,5-std::popcount(removed));
            if (!best) return 0;
        }
    return best;
}

// A mask records the collection of all subsets that can be killed.
// For a given pair of such masks, tabulate every relative slot order once.
using Scores = std::array<unsigned char,120>;

class PairingScores {
    std::array<std::array<unsigned,32>,120> permuted{};
    std::unordered_map<std::uint64_t,Scores> table;
public:
    PairingScores() {
        std::array<unsigned,5> p{0,1,2,3,4};
        unsigned n=0;
        do {
            for (unsigned subset=0;subset<32;++subset)
                for (unsigned i=0;i<5;++i)
                    if ((subset>>i)&1U) permuted[n][subset] |= 1U<<p[i];
            ++n;
        } while (std::next_permutation(p.begin(),p.end()));
    }

    const Scores& lookup(std::uint32_t left,std::uint32_t right) {
        std::uint64_t key=(std::uint64_t{left}<<32)|right;
        auto [it,inserted]=table.try_emplace(key,Scores{});
        if (inserted) {
            for (unsigned p=0;p<120;++p) {
                std::uint32_t moved=0;
                for (auto bits=right;bits;bits&=bits-1)
                    moved |= std::uint32_t{1}<<permuted[p][std::countr_zero(bits)];
                it->second[p]=remaining5(left,moved);
            }
        }
        return it->second;
    }
};

void five(const Places& place,const std::array<int,6>& ranks) {
    std::vector<std::pair<int,int>> products;
    int u,v;
    while (std::cin >> u >> v) {
        if (u<1 || u>127 || v<1 || v>127) throw std::runtime_error("invalid input factor");
        products.emplace_back(u,v);
    }
    if (products.size()!=40 || !std::is_sorted(products.begin(),products.end()) ||
            std::adjacent_find(products.begin(),products.end())!=products.end())
        throw std::runtime_error("expected forty distinct sorted products");
    PairingScores cache;
    unsigned choices=0;
    for (int a=0;a<40;++a)
    for (int b=0;b<a;++b)
    for (int c=0;c<b;++c)
    for (int d=0;d<c;++d)
    for (int e=0;e<d;++e) {
        std::array<int,5> ids{a,b,c,d,e}, left{}, right{};
        for (unsigned i=0;i<5;++i) {
            left[i]=products[ids[i]].first;
            right[i]=products[ids[i]].second;
        }
        auto l=killable(left,place), r=killable(right,place);
        Scores scores{};
        for (unsigned i=0;i<6;++i) {
            if (!ranks[i] || ((l[i]|r[i])>>31)) continue;
            const auto& contribution=cache.lookup(l[i],r[i]);
            for (unsigned p=0;p<120;++p)
                scores[p]+=std::min<int>(ranks[i],contribution[p]);
        }
        for (unsigned p=0;p<120;++p) {
            if (scores[p]<6) continue;
            for (int id:ids) std::cout<<id<<' ';
            std::cout<<p<<' '<<static_cast<unsigned>(scores[p])<<'\n';
        }
        ++choices;
    }
    std::cout<<"checked "<<120ULL*choices<<'\n';
}

int main(int argc,char** argv) try {
    Places place{};
    for (auto& entry : place)
        if (!(std::cin>>entry) || entry>=64) throw std::runtime_error("invalid place mask");
    if (place[0]) throw std::runtime_error("zero must be omitted from every place mask");
    if (argc==1) catalogue(place);
    else if (argc==2 && std::string(argv[1])=="five") five(place,{3,3,3,6,6,1});
    else if (argc==2 && std::string(argv[1])=="jet-five") five(place,{5,5,3,6,3,0});
    else throw std::runtime_error("usage: verify_four_shared [five|jet-five]");
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
