// All eight-dimensional linear sections of Mul5. No circuit enumeration.
// Check every output polar image, identify the low-image charts, and bound
// all 511 scalar polar ranks on each of the 21 unbalanced exceptions.
// Affine translation preserves these polar data; no nonlinear readouts are tested.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using U = unsigned;
using Rows = std::array<U,9>;

void must(bool p) { if(!p) throw std::logic_error("invariant"); }

U poly(U a,U b) {
    U v=0;
    for(; b; b>>=1,a<<=1) if(b&1) v^=a;
    return v;
}

bool dot(U a,U b) {return std::popcount(a&b)&1;}

void insert(Rows& B,U x) {
    for(int k=8;k>=0;--k) if(x>>k&1) {
        if(B[k]) x^=B[k];
        else {B[k]=x; return;}
    }
}

Rows normal(Rows B) {
    for(unsigned p=0;p<9;++p) if(B[p])
        for(unsigned i=p+1;i<9;++i) if (B[i]>>p&1) B[i]^=B[p];
    return B;
}

std::vector<U> elements(const Rows& B) {
    std::vector<U> result{0};
    for(auto d:B) if(d) {
        auto count = result.size();
        for(unsigned i=0;i<count;++i) result.push_back(result[i]^d);
    }
    return result;
}

unsigned rank(const Rows& B) {return std::count_if(B.begin(),B.end(),[](U x){return x!=0;});}

std::array<U,8> section(U a,U b) {
    unsigned p=0,q=0;
    for(;p<10&&!(a>>p&1);++p);
    for(;q<10&&!(((a>>p&b>>q)^(a>>q&b>>p))&1);++q);
    must(p<10&&q<10&&p!=q);
    U i=0;
    std::array<U,8> rows{};
    for(U k=0;k<10;++k)if(k!=p&&k!=q) {
        U u=(((a>>k & b>>q)^(a>>q & b>>k))&1)<<p;
        U v=(((a>>p & b>>k)^(a>>k & b>>p))&1)<<q;
        rows[i++]=(1u<<k)|u|v;
        must(!dot(a,rows[i-1])&&!dot(b,rows[i-1]));
    }
    return rows;
}

Rows map(const std::array<U,8>& s) {
    Rows B{};
    for(U i=0;i<8;++i) for(U j=i+1;j<8;++j) {
        U x=s[i],y=s[j];
        insert(B,poly(x&31,y>>5)^poly(y&31,x>>5));
    }
    return normal(B);
}

unsigned max_scalar_rank(const std::array<U,8>& section) {
    std::array<std::array<U,8>,8> polar{};
    for (U i=0; i<8; ++i)
        for (U j=0; j<8; ++j) {
            U x=section[i], y=section[j];
            polar[i][j]=poly(x & 31, y >> 5) ^ poly(y & 31, x >> 5);
        }
    unsigned maximum=0;
    for (U scalar=1; scalar<512; ++scalar) {
        Rows basis{};
        for (U i=0; i<8; ++i) {
            U row=0;
            for (U j=0; j<8; ++j)
                if (dot(scalar,polar[i][j])) row |= 1u << j;
            insert(basis,row);
        }
        maximum=std::max(maximum,rank(basis));
    }
    return maximum;
}

U key(U a,U b) {
    std::array<U,3> P{a,b,a^b};
    std::sort(P.begin(),P.end());
    return (P[0]<<10)|P[1];
}

int main() {
    std::map<Rows,U> polyImages;
    for(U g=1;g<8;++g) {
        Rows B{};
        for(U j=0;j<7;++j) insert(B,g<<j);
        polyImages[normal(B)]=g;
    }
    std::set<U> charts;
    for(U a=0;a<4;++a)for(U b=0;b<4;++b)for(U c=0;c<4;++c)for(U d=0;d<4;++d) {
        if(poly(a,d)==poly(b,c)) continue;
        std::array<U,8>s{};
        for(U i=0;i<4;++i) {
            s[i]=(a<<i)|(c<<(5+i));
            s[4+i]=(b<<i)|(d<<(5+i));
        }
        std::vector<U> orth;
        for(U m=1;m<1024;++m)
            if(std::none_of(s.begin(),s.end(),[&](U x){return dot(m,x);})) orth.push_back(m);
        must(orth.size()==3);
        charts.insert(key(orth[0],orth[1]));
    }
    std::map<U,U> uneven;
    for(U g=1;g<8;++g) {
        std::vector<U> orth;
        for(U n=1;n<32;++n)
            if(!dot(n,g)&&!dot(n,g<<1)&&!dot(n,g<<2)) orth.push_back(n);
        must(orth.size()==3);
        for(U same:{1u,32u,33u}) {
            auto k=key(poly(orth[0],same),poly(orth[1],same));
            must(!charts.contains(k)&&!uneven.contains(k));
            uneven[k]=g;
        }
    }
    must(uneven.size()==21);
    std::map<U,U> counts;
    std::map<Rows,U> eligible;
    std::map<U,U> identified;
    std::map<U,U> determinantSeen;
    unsigned total=0, found=0, unbal=0;
    for(U a=1;a<1024;++a)for(U b=a+1;b<1024;++b)if(b<(a^b)) {
        const auto domain=section(a,b);
        auto B=map(domain);
        auto k=rank(B);
        ++counts[k]; ++total;
        found+=charts.contains(key(a,b));
        if(k<=7) {
            const auto tag=key(a,b);
            must(charts.contains(tag)||uneven.contains(tag));
            if(uneven.contains(tag)) {
                must(polyImages.contains(B) && polyImages[B]==uneven[tag]);
                must(max_scalar_rank(domain)==6);
                ++unbal;
            }
            ++eligible[B];
            if(polyImages.contains(B)) {
                ++identified[polyImages[B]];
                if(charts.contains(key(a,b))) ++determinantSeen[polyImages[B]];
            }
        }
    }
    must(total==174251 && charts.size()==32 && found==32 && unbal==21);
    must(counts.size()==3 && counts[7]==53 && counts[8]==4614 && counts[9]==169584);
    must(eligible.size()==7 && identified.size()==7);
    std::cout << "All 511 scalar polar ranks checked on each of 21 unbalanced sections: maximum six.\n";
    std::cout<<"charts "<<charts.size()<<" distinct linear sections, "<<unbal
        <<" separate unbalanced sections with factor of length three"<<'\n';
    for(auto [r,c]:counts)std::cout<<"target rank "<<r<<" : "<<c<<'\n';
    std::cout<<"rank <=7 image spaces: "<<eligible.size()<<'\n';
    for(auto [B,c]:eligible) {
        std::cout<<"rank "<<rank(B)<<" multiplicity "<<c;
        if(polyImages.contains(B))
            std::cout<<" determinant "<<polyImages[B]<<" charts "<<determinantSeen[polyImages[B]];
        else {
            std::cout<<" nonstandard";
            for(auto b:B) if(b)std::cout<<' '<<b;
        }
        std::cout<<'\n';
    }
}
