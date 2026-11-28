// Count spanning multisets of five symmetric input forms in each supplied geometry.
// Each geometry lists the local intersections in coordinates on the common span.
// This checks the section bound; product existence with more mixed outputs is open.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

using Word = std::uint32_t;
struct Geometry {
    unsigned frequency;
    std::vector<std::pair<unsigned,int>> places;
};

// A bit at position J means that the sum of the forms in slot subset J is
// a nonzero element of the evaluation space. A killable set contains no such J.
int capacity(Word hits) {
    static std::unordered_map<Word,int> memo;
    auto [it,inserted]=memo.try_emplace(hits);
    if (!inserted) return it->second;
    constexpr Word missing_bit[]{0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff};
    Word forbidden=hits;
    for (unsigned i=0;i<5;++i) forbidden |= (forbidden & missing_bit[i])<<(1U<<i);
    int result=5;
    for (Word a=~forbidden;a;a&=a-1)
        for (Word b=~forbidden;b;b&=b-1) {
            unsigned killed=std::countr_zero(a) | std::countr_zero(b);
            result=std::min(result,5-std::popcount(killed));
        }
    return it->second=result;
}

int main() try {
    std::array<std::vector<Geometry>,6> layouts;
    std::array<std::map<Word,unsigned>,6> indices;
    std::array<std::vector<Word>,6> spaces;
    int required,dimension,places;
    unsigned frequency;
    if (!(std::cin>>required) || required<1) throw std::runtime_error("expected savings threshold");
    while (std::cin>>dimension>>frequency>>places) {
        if (dimension<1 || dimension>5 || !frequency || places<1)
            throw std::runtime_error("invalid geometry");
        Geometry g{frequency,{}};
        for (int i=0;i<places;++i) {
            int rank; Word points;
            if (!(std::cin>>rank>>points) || rank<1 || !points || (points&1) ||
                    std::bit_width(points)>(1U<<dimension))
                throw std::runtime_error("invalid local intersection");
            auto [it,added]=indices[dimension].emplace(points,spaces[dimension].size());
            if (added) spaces[dimension].push_back(points);
            g.places.emplace_back(it->second,rank);
        }
        layouts[dimension].push_back(g);
    }
    for (int s=1;s<=5;++s) {
        std::vector<int> caps(spaces[s].size());
        const int top=(1<<s)-1;
        std::uint64_t spanning=0,survived=0;
        for (int a=1;a<=top;++a)
        for (int b=a;b<=top;++b)
        for (int c=b;c<=top;++c)
        for (int d=c;d<=top;++d)
        for (int e=d;e<=top;++e) {
            std::array<int,5> forms{a,b,c,d,e};
            std::array<unsigned,32> sums{};
            std::array<Word,32> preimage{};
            Word present=1;
            for (unsigned j=1;j<32;++j) {
                sums[j]=sums[j&(j-1)] ^ forms[std::countr_zero(j)];
                preimage[sums[j]] |= Word{1}<<j;
                present |= Word{1}<<sums[j];
            }
            if (std::popcount(present)!=1<<s) continue;
            ++spanning;
            for (unsigned j=0;j<spaces[s].size();++j) {
                Word hits=0;
                for (auto v=spaces[s][j];v;v&=v-1) hits |= preimage[std::countr_zero(v)];
                caps[j]=capacity(hits);
            }
            for (const auto& g:layouts[s]) {
                int saving=0;
                for (auto [idx,rank]:g.places) saving+=std::min(rank,caps[idx]);
                if (saving>=required) survived+=g.frequency;
            }
        }
        std::cout<<s<<' '<<spanning<<' '<<survived<<'\n';
    }
    return 0;
} catch (const std::exception& err) {
    std::cerr<<err.what()<<'\n';
    return 2;
}
