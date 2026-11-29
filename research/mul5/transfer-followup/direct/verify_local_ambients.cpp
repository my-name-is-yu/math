// Independent fixed-point census for the four-output map. All Boolean
// functions are 64-bit truth tables. The closure code does not read a
// search manifest or a table of proposed high directions.
#ifdef NDEBUG
#error "Enable assertions for this verifier"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

using T = std::uint64_t;
using K = std::uint32_t;
using Table = std::unordered_map<T,K>;

// First seven evaluations are the origin and the six unit vectors. A
// homogeneous quadratic then has zero at all these positions.
struct Cube {
    std::vector<unsigned> points;
    std::array<T,64> linear{};
    T target[4]{};
    Cube() {
        for (int weight=0; weight<=6; ++weight)
            for (unsigned x=0; x<64; ++x) if (__builtin_popcount(x)==weight) points.push_back(x);
        for (unsigned i=0; i<64; ++i) {
            unsigned x=points[i];
            for (unsigned l=0; l<64; ++l) if (__builtin_parity(x&l)) linear[l] |= T(1)<<i;
            bool a=x&1, b=x&2, c=x&4, d=x&8, e=x&16, f=x&32;
            bool u=a&(b^d), v=(a^c)&d, w=((a^b^c)&(a^d))^a;
            bool p=u^w, q=u^v, high=(p^e)&(q^f);
            const int values[]={p,q,high^bool((p^e^a)&(q^f^d)),high^bool((p^e^b)&(q^f^c))^u};
            for (int j=0; j<4; ++j) if (values[j]) target[j] |= T(1)<<i;
        }
    }
    T homogeneous(T f) const {
        T c = f&1 ? ~T(0):0;
        f ^= c;
        return f ^ linear[(f>>1)&63];
    }
    int degree_on_fiber(T f, int a, int b, int va, int vb) const {
        std::vector<unsigned> base;
        for (unsigned x=1; x<64; ++x)
            if (!__builtin_parity(a&x) && !__builtin_parity(b&x)) {
                std::set<unsigned> s{0};
                for(auto t:base) {auto copy=s; for(auto y:copy)s.insert(y^t);}
                if (!s.count(x)) base.push_back(x);
            }
        unsigned origin=0;
        while (__builtin_parity(a&origin)!=va || __builtin_parity(b&origin)!=vb) ++origin;
        unsigned m=1u<<base.size();
        std::vector<unsigned> tt(m);
        for (unsigned i=0; i<m; ++i) {
            unsigned x=origin;
            for (unsigned j=0;j<base.size();j++) if (i>>j&1)x^=base[j];
            auto k=std::find(points.begin(),points.end(),x)-points.begin();
            tt[i]=(f>>k)&1;
        }
        for(unsigned d=1;d<m;d*=2)for(unsigned i=0;i<m;i++)if(i&d)tt[i]^=tt[i^d];
        int degree=-1;
        for(unsigned i=0;i<m;i++) if(tt[i]) degree=std::max(degree,__builtin_popcount(i));
        return degree;
    }
};

// Clear interpolation pivots for affines and S. At the same time record
// the five S coefficients in the bottom five vacated interpolation bits.
struct Coordinates {
    T rows[64]{}, labels[64]{}, chunk[8][256]{};
    void row(T f,T l) {
        while (f) {
            int i=__builtin_ctzll(f);
            if (!rows[i]) {rows[i]=f;labels[i]=l;return;}
            f^=rows[i];l^=labels[i];
        }
        assert(l==0);
    }
    void finish() {
        for (int i=0;i<64;i++) {
            T f=T(1)<<i,l=0;
            for (int j=0;j<64;j++) if (f>>j&1) {f^=rows[j];l^=labels[j];}
            assert(!(f&127));
            T result=f|l;
            for(unsigned x=0;x<256;x++)if(x>>(i%8)&1)chunk[i/8][x]^=result;
        }
    }
    T operator()(T f) const {
        T out=0;
        for (unsigned i=0;i<8;i++) {out^=chunk[i][f&255]; f>>=8;}
        return out;
    }
};
K adjoin(K s,unsigned x) {
    if ((s>>x)&1) return s;
    K old=s;
    while(old) {unsigned i=__builtin_ctz(old);old&=old-1;s|=K(1)<<(i^x);}
    return s;
}

using namespace std;
int main() {
    Cube cube;
    Coordinates targetBasis;
    targetBasis.row(~T(0),0);
    for(int j=0;j<6;j++)targetBasis.row(cube.linear[1<<j],0);
    for(auto f:cube.target)targetBasis.row(f,0);
    targetBasis.finish();
    map<T,set<T>> bank;
    map<T,pair<unsigned,unsigned>> factors;
    for(unsigned a=1;a<64;a++)for(unsigned b=a+1;b<64;b++)if(b<(a^b)) {
        T atom=cube.homogeneous(cube.linear[a]&cube.linear[b]);
        bank[targetBasis(atom)].insert(atom);factors[atom]={a,b};
    }
    assert(factors.size()==651 && bank.size()==591 && !bank.count(0));
    map<int,int> widths;
    unsigned totalHigh=0,totalGrowth=0,viable=0,winningSpaces=0,fibers=0;
    for(const auto &[direction, blades] : bank) {
        ++widths[blades.size()];
        Coordinates basis;
        basis.row(~T(0),0);
        for(int j=0;j<6;j++)basis.row(cube.linear[1<<j],0);
        for(int j=0;j<4;j++)basis.row(cube.target[j],T(1)<<j);
        basis.row(direction,16);basis.finish();
        K start=1;
        for(auto f:blades){T z=basis(f);assert(z<32);start=adjoin(start,z);}
        set<T> quadratic{0};
        for (int i=0;i<6;i++) for(int j=i+1;j<6;j++) {
            T q=basis(cube.linear[1<<i]&cube.linear[1<<j])&~T(31);
            auto prior=quadratic;
            for(auto z:prior)quadratic.insert(z^q);
        }
        assert(quadratic.size()==1024);
        T low[32]{};
        for(unsigned i=1;i<32;i++) {
            unsigned b=__builtin_ctz(i);
            low[i]=low[i&(i-1)] ^ (b==4?direction:cube.target[b]);
        }
        auto products=[&](K reachable,const set<T>* want) {
            Table records;
            vector<T> operands;
            for(unsigned i=0;i<32;i++)if((reachable>>i)&1)
                for(auto l:cube.linear)operands.push_back(l^low[i]);
            for(unsigned i=1;i<operands.size();i++)for(unsigned j=0;j<i;j++) {
                T packed=basis(operands[i]&operands[j]);
                T key=packed&~T(31);
                if(!want || want->count(key))records[key] |= K(1)<<(packed&31);
            }
            return records;
        };
        Table initial=products(start,nullptr);
        map<T,unsigned> chosen;
        map<K,set<T>> todo;
        set<T> full;
        auto update=[&](T key,K old,K achievable) {
            K next=old;
            for(K bits=achievable;bits;bits&=bits-1)next=adjoin(next,chosen.at(key)^__builtin_ctz(bits));
            if(next==~K(0))full.insert(key);
            else if(next!=old)todo[next].insert(key);
            return next!=old;
        };
        for(auto [h,observed]:initial) if (!quadratic.count(h)) {
            totalHigh++;chosen[h]=__builtin_ctz(observed);
            totalGrowth+=update(h,start,observed);
        }
        while(!todo.empty()){
            const auto [old,group]=*todo.begin();
            todo.erase(todo.begin());
            auto obs=products(old,&group);
            for(auto key:group)update(key,old,obs.at(key));
        }
        if(full.empty()) continue;
        winningSpaces++;
        set<T> expected;
        for(auto p:vector<pair<int,int>>{{1,10},{5,8},{7,9}})
            expected.insert(cube.homogeneous(cube.linear[p.first]&cube.linear[p.second]));
        assert(blades==expected);
        for(auto f:full) {
            viable++;
            assert(cube.degree_on_fiber(f,0,0,0,0)==4);
            for(auto d:blades) for(int i=0;i<4;i++) {
                auto [a,b]=factors.at(d);
                assert(cube.degree_on_fiber(f,a,b,i&1,i>>1)==3);
                fibers++;
            }
        }
    }
    const map<int,int> expectedWidths{{1,541},{2,40},{3,10}};
    assert(widths==expectedWidths && totalHigh==1564744 && totalGrowth==35924);
    assert(winningSpaces==1 && viable==32 && fibers==384);
    cout<<"First-blade extensions by multiplicity:";
    for(auto [size,count]:widths)cout<<' '<<size<<'/'<<count;
    cout<<"\nFirst-high cosets across extensions: "<<totalHigh<<"; initially grow: "<<totalGrowth
        <<"; final winning extensions/ambients: "<<winningSpaces<<'/'<<viable
        <<"; cubic fibers: "<<fibers<<'\n';
}
