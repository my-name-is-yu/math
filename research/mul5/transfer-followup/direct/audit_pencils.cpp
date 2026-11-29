// Independently verify every map on a five-covector hyperplane has an
// extension whose restricted output space is not spanned by its blades.
// Usage: verify_pencils verify_pencils_automorphisms.txt
#ifdef NDEBUG
#error "Enable assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Action = array<int,64>;
using Flat = array<unsigned,4>;
int wd[64][64];
Flat F={578,513,4693,1830};
struct Space {
    unsigned piv[15]{}, d=0;
    bool add(unsigned v){
        while(v) {
            int i=__builtin_ctz(v);
            if(!piv[i]){piv[i]=v;++d;return true;}
            v^=piv[i];
        }
        return false;
    }
};
struct Group {vector<Action> primal,dual;};
int coeff[6][6],qcoset[32768],nb[2048],blades[2048][4];
Group group;

void initialize(const char *path){
    for(int x=0;x<64;x++)for(int y=0;y<64;y++){
        int k=0;
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)
            wd[x][y]|=((((x>>i)&(y>>j))^((x>>j)&(y>>i)))&1)<<k;
    }
    vector<unsigned> W{0};
    for(auto w:F) {auto old=W;for(auto z:old)W.push_back(z^w);}
    int k=0;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)
        for(int h=0;h<4;h++) coeff[i][j]|=(F[h]>>k&1)<<h;
    set<unsigned> unassigned;
    for(unsigned x=0;x<32768;x++)unassigned.insert(x);
    int label=0;
    while(!unassigned.empty()){
        unsigned first=*unassigned.begin();
        for(auto w:W){assert(unassigned.erase(first^w));qcoset[first^w]=label;}
        ++label;
    }
    assert(label==2048);
    for(int x=0;x<32768;x++)for(int i=0;i<15;i++)
        assert(qcoset[x^(1<<i)]==(qcoset[x]^qcoset[1<<i]));
    int found=0;
    for(int x=1;x<64;x++)for(int y=x+1;y<64;y++)if(y<(x^y)){
        int w=wd[x][y],c=qcoset[w];
        assert(c!=0 && nb[c]<3);
        blades[c][nb[c]++]=w; ++found;
    }
    assert(found==651);

    ifstream input(path);
    vector<array<int,6>> columns;
    array<int,6> cols;
    while(input>>cols[0]){
        for(int i=1;i<6;i++) assert(input>>cols[i]);
        columns.push_back(cols);
    }
    assert(columns.size()==192);
    set<array<int,6>> member(columns.begin(),columns.end());
    assert(member.size()==columns.size());
    for(auto m:columns){
        Action direct{},dual{};
        for(int x=0;x<64;x++){
            for(int i=0;i<6;i++){
                if((x>>i)&1)direct[x]^=m[i];
                dual[x]|=__builtin_parity(x&m[i])<<i;
            }
        }
        assert(set<int>(direct.begin(),direct.end()).size()==64);
        assert(set<int>(dual.begin(),dual.end()).size()==64);
        // Evaluate the pullback on the six covectors and their blades.
        Flat images{};
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int h=0;h<4;h++)
            if(coeff[i][j]>>h&1) images[h]^=wd[dual[1<<i]][dual[1<<j]];
        for(auto z:images)assert(qcoset[z]==0);
        group.primal.push_back(direct);group.dual.push_back(dual);
    }
    for(auto &a:group.primal)for(auto b:columns){
        for(auto &x:b)x=a[x];
        assert(member.count(b));
    }
}

bool blade_generated(const Flat &rows){
    // Collect each quotient label exactly once without using a
    // canonical generator matrix for the individual restricted maps.
    unsigned labels[16]={0}, n=1, d=4;
    for(auto q:rows){
        unsigned label=qcoset[q];
        bool member=false;
        for(unsigned i=0;i<n;i++)if(labels[i]==label){member=true;break;}
        if(member)continue;
        for(unsigned i=0;i<n;i++)labels[n+i]=labels[i]^label;
        n*=2;++d;
    }
    unsigned count=0;
    for(unsigned i=0;i<n;i++)count+=nb[labels[i]];
    if(count<d)return false;
    Space S;
    for(unsigned i=0;i<n;i++)for(int j=0;j<nb[labels[i]];j++)
        if(S.add(blades[labels[i]][j])&&S.d==d)return true;
    return false;
}
struct Census {
    int b,j,active[5],row[6]{};
    uint64_t labeled=0,represented=0,failAtZero=0,allUncovered=0;
    Census(int direction): b(direction),j(__builtin_ctz(direction)){
        unsigned k=0;
        for(int i=0;i<6;i++)if(i!=j)active[k++]=i;
    }
    bool is_covered(){
        // The unique representative L0 has j-th coordinate identically
        // zero. The arbitrary extensions are L0(x)+b*t(x), t any covector.
        Flat q{},r{};
        assert(row[j]==0);
        for(int i=0;i<6;i++)for(int k=i+1;k<6;k++){
            int s=wd[row[i]][row[k]];
            int linear=((b>>i)&1?row[k]:0)^((b>>k)&1?row[i]:0);
            for(int h=0;h<4;h++)if(coeff[i][k]>>h&1){q[h]^=s;r[h]^=linear;}
        }
        for(unsigned t=0;t<64;t++){
            Flat projected;
            for(int h=0;h<4;h++)projected[h]=q[h]^wd[r[h]][t];
            if(!blade_generated(projected)){
                if(!t)++failAtZero;
                return true;
            }
        }
        return false;
    }
    void run(int k,const vector<unsigned>& stabilizer,uint64_t weight){
        if(k==5){++represented;labeled+=weight;if(!is_covered())++allUncovered;return;}
        if(stabilizer.size()==1){
            for(int x=0;x<64;x++){row[active[k]]=x;run(k+1,stabilizer,weight);}
            return;
        }
        uint64_t visited=0;
        for(int x=0;x<64;x++)if(!(visited>>x&1)){
            vector<unsigned> fix;
            uint64_t orbit=0;
            for(auto g:stabilizer){
                auto y=group.dual[g][x];orbit|=uint64_t(1)<<y;
                if(y==x)fix.push_back(g);
            }
            assert(!(visited&orbit));visited|=orbit;
            assert(__builtin_popcountll(orbit)*fix.size()==stabilizer.size());
            row[active[k]]=x;run(k+1,fix,weight*__builtin_popcountll(orbit));
        }
        assert(visited==~uint64_t(0));
    }
};
int main(int argc,char**argv){
    if(argc!=2){cerr<<"Pass the 192 substitution matrices as a text file.\n";return 2;}
    initialize(argv[1]);
    vector<unsigned> all;
    for(unsigned i=0;i<group.primal.size();i++)all.push_back(i);
    set<int> done;
    for(int b: {1,2,5}){
        set<int> orbit;
        for(auto &g:group.primal)orbit.insert(g[b]);
        for(auto y:orbit)assert(done.insert(y).second && (y&15));
        Census c(b);
        c.run(0,all,1);
        cout<<"b="<<b<<" primal orbit="<<orbit.size()<<" assignments="<<c.labeled
            <<" representatives="<<c.represented<<" rejected at zero="<<c.failAtZero
            <<" with no failing extension="<<c.allUncovered<<endl;
        assert(c.represented==5700715 && c.labeled==(uint64_t(1)<<30) && c.allUncovered==0);
    }
    assert(done.size()==60);
}
