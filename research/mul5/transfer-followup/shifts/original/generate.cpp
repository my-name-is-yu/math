// Find one-level circuits covering subsets of returns from the fixed six-input pair.
// Usage: c++ -O3 -std=c++17 generate.cpp -o /tmp/gen && /tmp/gen > coefficients.txt
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
using Truth = std::uint64_t;
constexpr int variables = 6;
constexpr int quadratic_terms = 15;

struct Space {
    std::array<Mask, quadratic_terms> pivot{};
    int dimension = 0;
    Mask reduce(Mask x) const {
        for (int i = quadratic_terms - 1; i >= 0; --i)
            if ((x >> i) & 1) x ^= pivot[i];
        return x;
    }
    bool insert(Mask x) {
        x = reduce(x);
        if (!x) return false;
        int top = 31 - __builtin_clz(x);
        pivot[top] = x;
        ++dimension;
        return true;
    }
};

Truth anf(Truth t) {
    for (int j = 0; j < variables; ++j)
        for (int x = 0; x < 64; ++x)
            if ((x >> j) & 1) t ^= ((t >> (x ^ (1 << j))) & 1) << x;
    return t;
}

Mask quadratic(Truth t) {
    Mask q = 0;
    int pos = 0;
    for (int i = 0; i < variables; ++i)
        for (int j = i + 1; j < variables; ++j, ++pos)
            q |= (((t ^ (t >> (1 << i)) ^ (t >> (1 << j))
                   ^ (t >> ((1 << i) | (1 << j))))) & 1) << pos;
    return q;
}

struct Product {
    Mask left, right, quadratic;
    Truth value;
};
struct Circuit {
    Mask coverage;
    int cost;
};

// An extension of dimension at most two suffices for the reported bound.
// Only keep extensions whose rank-one products span the whole extension.
Space find_extension(const Space& target, const std::vector<Product>& products) {
    std::map<Mask, Space> fibers;
    for (const auto& product : products)
        fibers[target.reduce(product.quadratic)].insert(product.quadratic);
    auto join = [&](Space& space, Mask id) {
        auto it = fibers.find(id);
        if (it != fibers.end())
            for (Mask x : it->second.pivot) if (x) space.insert(x);
    };
    Space zero;
    join(zero, 0);
    if (zero.dimension == target.dimension) return zero;
    for (auto left = fibers.upper_bound(0); left != fibers.end(); ++left) {
        Space line = zero;
        join(line, left->first);
        if (line.dimension == target.dimension + 1) return line;
    }
    for (auto left = fibers.upper_bound(0); left != fibers.end(); ++left) {
        Space line = zero;
        join(line, left->first);
        for (auto right = std::next(left); right != fibers.end(); ++right) {
            Space plane = line;
            join(plane, right->first);
            join(plane, left->first ^ right->first);
            if (plane.dimension == target.dimension + 2) return plane;
        }
    }
    throw std::runtime_error("no usable extension found");
}

int main() {
    std::array<Truth, 64> linear{};
    for (Mask m = 0; m < 64; ++m)
        for (int x = 0; x < 64; ++x)
            if (__builtin_parity(m & x)) linear[m] |= Truth(1) << x;
    Truth a=linear[1], b=linear[2], c=linear[4], d=linear[8];
    Truth u=a & (b^d), v=(a^c) & d, w=((a^b^c) & (a^d)) ^ a;
    Truth p=u^w^linear[16], q=u^v^linear[32];
    std::vector<Truth> outputs{u,v,w};
    Truth high = 0;
    for (int i=0; i<64; ++i)
        if (__builtin_popcount(i)>2) high |= Truth(1) << i;
    for (Mask l=0; l<64; ++l)
        for (Mask m=0; m<64; ++m) {
            if (!(l|m)) continue;
            Truth value = (p&q) ^ ((p^linear[l]) & (q^linear[m]));
            if (!(anf(value)&high)) outputs.push_back(value);
        }
    if (outputs.size()!=18) throw std::runtime_error("unexpected number of shifts");
    std::vector<Mask> forms;
    for (Truth value:outputs) forms.push_back(quadratic(value));
    std::vector<Product> products;
    std::vector<bool> seen(1 << quadratic_terms);
    for (Mask l=1; l<64; ++l)
        for (Mask m=l+1; m<64; ++m) {
            Truth value=linear[l]&linear[m];
            Mask product=quadratic(value);
            if (!seen[product]) {
                seen[product]=true;
                products.push_back({l,m,product,value});
            }
        }
    std::vector<Circuit> circuits;
    std::cout << "# cost | left:right pairs | output index:combined coefficient mask\n";
    for (int r=0; r<=15; ++r)
        for (Mask subset=0; subset<(1U<<15); ++subset) {
            if (__builtin_popcount(subset)!=r) continue;
            Space target;
            for (int i=0; i<3; ++i) target.insert(forms[i]);
            for (int i=0; i<15; ++i)
                if ((subset>>i)&1) target.insert(forms[i+3]);
            if (target.dimension!=r+3) continue;
            Space ext=find_extension(target,products);
            auto covers=[&](const Circuit& cir){
                return cir.cost<=ext.dimension && (subset & ~cir.coverage)==0;
            };
            if (std::any_of(circuits.begin(),circuits.end(),covers)) continue;
            Space built;
            std::vector<Product> gates;
            for (const auto& prod:products)
                if (!ext.reduce(prod.quadratic) && built.insert(prod.quadratic))
                    gates.push_back(prod);
            int k=static_cast<int>(gates.size());
            std::map<Mask,std::pair<Truth,Mask>> values{{0,{0,0}}};
            for (int i=0;i<k;++i) {
                auto old=values;
                for (auto [eq,entry]:old)
                    values.emplace(eq^gates[i].quadratic,
                                   std::make_pair(entry.first^gates[i].value,
                                                  entry.second|(1U<<i)));
            }
            std::cout << k << " |";
            for(const auto& gate:gates) std::cout<<" "<<gate.left<<":"<<gate.right;
            std::cout<<" |";
            Mask coverage=0;
            for (int i=0;i<18;++i) {
                auto it=values.find(forms[i]);
                if(it==values.end()) continue;
                Truth residual=anf(outputs[i]^it->second.first);
                Mask correction=residual&1;
                for(int j=0;j<6;++j)
                    correction |= ((residual>>(1<<j))&1) << (j+1);
                Mask coeff=(it->second.second<<7) | correction;
                std::cout<<" "<<i<<":"<<coeff;
                if(i>=3) coverage |= 1U<<(i-3);
            }
            std::cout<<"\n";
            circuits.push_back({coverage,k});
        }
    std::cerr<<circuits.size()<<" covering circuits\n";
}
