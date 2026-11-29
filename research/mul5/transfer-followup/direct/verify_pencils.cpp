// Verify the five imposed factor directions in the 13-product obstruction.
// clang++ -O3 -std=c++17 verify_pencils.cpp -o /tmp/verify_pencils
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#ifdef NDEBUG
#error Run this checker with assertions enabled
#endif
using Word = unsigned;
using Map = std::array<Word, 6>;
using Forms = std::array<Word, 4>;

int parity(Word s) { return __builtin_parity(s); }
Word output(Word x) {
    Word a=x&1, b=(x>>1)&1, c=(x>>2)&1, d=(x>>3)&1, e=(x>>4)&1, f=(x>>5)&1;
    Word u=a&(b^d), v=(a^c)&d, w=((a^b^c)&(a^d))^a;
    Word P=u^w, Q=u^v, p=P^e, q=Q^f, h=p&q;
    return P | (Q<<1) | ((h^((p^a)&(q^d)))<<2) | ((u^h^((p^b)&(q^c)))<<3);
}

template<std::size_t N>
bool insert(std::array<Word,N>& pivots, Word v) {
    for (int bit=int(N)-1; bit>=0; --bit) {
        if ((v>>bit)&1) {
            if (!pivots[bit]) { pivots[bit]=v; return true; }
            v ^= pivots[bit];
        }
    }
    return false;
}

Word polar[64][64], wedge[64][64], coset[1<<15];
std::array<std::vector<Word>,1<<15> blades;
std::vector<Map> automorphisms;

// Record constraints on an unknown linear map between four-bit polar values.
// A new pair must respect every relation between the previous inputs.
struct ConstraintMap {
    Forms inputs{}, images{};
    bool impose(Word x, Word y) {
        for (int i=3; i>=0; --i) {
            if (!((x>>i)&1)) continue;
            if (!inputs[i]) { inputs[i]=x; images[i]=y; return true; }
            x ^= inputs[i];
            y ^= images[i];
        }
        return y==0;
    }
};

void find_automorphisms(int depth, Map& basisImages,
                        std::array<Word,6> seen, ConstraintMap constraints) {
    if (depth==6) { automorphisms.push_back(basisImages); return; }
    for (Word v=1; v<64; ++v) {
        auto extended=seen;
        if (!insert(extended,v)) continue;
        auto next=constraints;
        bool consistent=true;
        for (int j=0; j<depth; ++j) {
            if (!next.impose(polar[1<<j][1<<depth],polar[basisImages[j]][v])) {
                consistent=false; break;
            }
        }
        if (consistent) {
            basisImages[depth]=v;
            find_automorphisms(depth+1,basisImages,extended,next);
        }
    }
}

void prepare() {
    for (Word x=0; x<64; ++x) for (Word y=0; y<64; ++y) {
        polar[x][y]=output(0)^output(x)^output(y)^output(x^y);
        int bit=0;
        for (int i=0; i<6; ++i) for (int j=i+1; j<6; ++j) {
            wedge[x][y] |= ((((x>>i)&(y>>j))^((x>>j)&(y>>i)))&1) << bit++;
        }
    }
    std::array<Word,16> target{};
    for (Word mask=0; mask<16; ++mask) {
        int bit=0;
        for (int i=0; i<6; ++i) for (int j=i+1; j<6; ++j)
            target[mask] |= Word(parity(mask & polar[1<<i][1<<j])) << bit++;
    }
    auto ordered=target;
    std::sort(ordered.begin(),ordered.end());
    assert(std::adjacent_find(ordered.begin(),ordered.end())==ordered.end());
    for (Word w=0; w<(1<<15); ++w) {
        coset[w]=w;
        for (Word z:target) coset[w]=std::min(coset[w],w^z);
    }
    std::array<bool,1<<15> decomposable{};
    for (int x=1; x<64; ++x) for (int y=1; y<x; ++y) decomposable[wedge[x][y]]=true;
    assert(std::count(decomposable.begin(),decomposable.end(),true)==651);
    for (Word w=1; w<(1<<15); ++w) if (decomposable[w]) blades[coset[w]].push_back(w);
    std::array<int,4> histogram{};
    for (const auto& group:blades) if (!group.empty()) {
        assert(group.size()<4);
        ++histogram[group.size()];
    }
    assert((histogram==std::array<int,4>{0,541,40,10}));
    Map images{};
    find_automorphisms(0,images,{},{});
    assert(automorphisms.size()==192);
}

// U_L = U + span(q). Enumerate its U-cosets, then compute the rank of all
// blades in those cosets. No assumption on dim(U_L) is needed.
bool internally_generated(const Forms& q) {
    std::array<Word,16> representatives{};
    int count=1,dimension=4;
    for (Word v:q) {
        bool present=false;
        for (int j=0; j<count; ++j)
            if (coset[representatives[j]]==coset[v]) { present=true; break; }
        if (!present) {
            for (int j=0; j<count; ++j) representatives[count+j]=representatives[j]^v;
            count*=2;
            ++dimension;
        }
    }
    int available=0;
    for (int j=0; j<count; ++j) available+=int(blades[coset[representatives[j]]].size());
    if (available<dimension) return false;
    std::array<Word,15> pivots{};
    int rank=0;
    for (int j=0; j<count; ++j)
        for (Word v:blades[coset[representatives[j]]]) rank+=insert(pivots,v);
    return rank==dimension;
}

using Action = std::array<Word,64>;
std::vector<Action> primal,dual;
void build_actions() {
    for (const auto& images:automorphisms) {
        Action p{},d{};
        for (Word v=0; v<64; ++v) for (int j=0; j<6; ++j) {
            if ((v>>j)&1) p[v]^=images[j];
            d[v]|=Word(parity(v&images[j]))<<j;
        }
        primal.push_back(p); dual.push_back(d);
    }
}

struct PencilCheck {
    Word coefficient[6][6]{};
    Map rows{};
    std::uint64_t representatives=0,covered=0,passFirst=0,uncovered=0;

    explicit PencilCheck(Word b) {
        Map covectors{},coordinates{};
        std::array<Word,6> pivots{};
        int n=0;
        for (Word s=1; s<64 && n<5; ++s)
            if (!parity(s&b) && insert(pivots,s)) covectors[n++]=s;
        assert(n==5);
        for (Word s=1; s<64; ++s) if (parity(s&b)) { covectors[5]=s; break; }
        for (Word x=0; x<64; ++x) {
            Word v=0;
            for (int j=0; j<6; ++j) v|=Word(parity(x&covectors[j]))<<j;
            for (int j=0; j<6; ++j) if (v==(1u<<j)) coordinates[j]=x;
        }
        for (int i=0; i<6; ++i) {
            assert(coordinates[i]);
            for (int j=0; j<6; ++j) coefficient[i][j]=polar[coordinates[i]][coordinates[j]];
        }
    }

    bool all_extensions_generated() {
        Forms base{},cross{};
        for (int i=0; i<5; ++i) {
            for (int j=0; j<i; ++j) {
                Word w=wedge[rows[i]][rows[j]];
                for (int k=0; k<4; ++k)
                    if ((coefficient[i][j]>>k)&1) base[k]^=w;
            }
            for (int k=0; k<4; ++k)
                if ((coefficient[i][5]>>k)&1) cross[k]^=rows[i];
        }
        if (!internally_generated(base)) return false;
        ++passFirst;
        for (Word last=1; last<64; ++last) {
            Forms q=base;
            for (int k=0; k<4; ++k) q[k]^=wedge[last][cross[k]];
            if (!internally_generated(q)) return false;
        }
        return true;
    }

    // Enumerate indexed five-tuples up to the A-variable automorphisms.
    // The stabilizer acts on the next entry without changing earlier entries.
    void visit(int depth,const std::vector<int>& stabilizer) {
        if (depth==5) {
            ++representatives;
            assert(automorphisms.size()%stabilizer.size()==0);
            covered+=automorphisms.size()/stabilizer.size();
            uncovered+=all_extensions_generated();
            return;
        }
        if (stabilizer.size()==1) {
            for (Word x=0; x<64; ++x) { rows[depth]=x; visit(depth+1,stabilizer); }
            return;
        }
        std::array<bool,64> seen{};
        for (Word x=0; x<64; ++x) if (!seen[x]) {
            std::vector<int> next;
            for (int g:stabilizer) {
                Word y=dual[g][x]; seen[y]=true;
                if (y==x) next.push_back(g);
            }
            rows[depth]=x;
            visit(depth+1,next);
        }
    }
};

int main() {
    prepare();
    build_actions();
    std::vector<int> group;
    for (int j=0; j<int(automorphisms.size()); ++j) group.push_back(j);
    std::array<bool,64> seen{};
    std::vector<std::pair<Word,int>> orbits;
    for (Word b=1; b<64; ++b) if (!seen[b]) {
        int size=0;
        for (const auto& g:primal) if (!seen[g[b]]) {seen[g[b]]=true; ++size;}
        orbits.emplace_back(b,size);
        bool exceptional=(b&15)==0;
        for (const auto& g:primal) assert(((g[b]&15)==0)==exceptional);
        if (exceptional) continue;
        PencilCheck test(b);
        test.visit(0,group);
        assert(test.covered==(std::uint64_t(1)<<30)); // 64^5 assignments
        assert(test.representatives==5700715 && test.uncovered==0);
        assert(test.passFirst==(b==2 ? 468800u : 210240u));
        std::printf("b=%u orbit=%d representatives=%llu covered=%llu pass-first=%llu all-64=%llu\n",
                    b,size,(unsigned long long)test.representatives,(unsigned long long)test.covered,
                    (unsigned long long)test.passFirst,(unsigned long long)test.uncovered);
    }
    assert((orbits==std::vector<std::pair<Word,int>>{{1,24},{2,12},{5,24},{16,3}}));
    puts("192 target automorphisms; all 60 directed pencil cases covered");
}
