// Emit the potentially expensive, essentially seven-input triples in a five-AND
// history with two independent high directions. Cheap rank profiles and targets
// with a common polar radical have separate arguments in PROOF.md. This program
// does not perform flat synthesis: verify_five.py checks all its terminal words.
#include "../normalized_products.hpp"
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <set>

namespace {
using State = std::pair<int, Table>;
using States = std::set<State>;
constexpr Table first = Table(1) << 3;  // ANF monomial x0*x1
std::array<unsigned char, 1 << 21> ranks;
std::array<std::array<unsigned,128>,21> derivatives;
std::set<std::pair<unsigned,unsigned>> targets;

unsigned shadow(Table anf) {
    unsigned word = 0, k = 0;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j)
        word |= unsigned((anf >> ((1<<i) | (1<<j))) & 1) << k++;
    return word;
}

void prepare() {
    std::vector<unsigned> blades;
    for (unsigned a = 0; a < 128; ++a) for (unsigned b = a+1; b < 128; ++b) {
        if (b >= (a^b)) continue;
        unsigned d = 0, k = 0;
        for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j)
            d |= (((a>>i & b>>j) ^ (a>>j & b>>i)) & 1) << k++;
        blades.push_back(d);
    }
    // In dimension seven the alternating ranks are 0,2,4,6. Congruence
    // reduction to symplectic blocks makes rank/2 the minimum blade count.
    ranks.fill(6);
    for (auto a : blades) for (auto b : blades) ranks[a^b] = 4;
    for (auto d : blades) ranks[d] = 2;
    ranks[0] = 0;
    unsigned k = 0;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j, ++k)
        for (unsigned v = 0; v < 128; ++v)
            derivatives[k][v] = ((v >> i & 1) << j) ^ ((v >> j & 1) << i);
}

unsigned derivative(unsigned q, unsigned v) {
    unsigned result = 0;
    while (q) {
        result ^= derivatives[std::countr_zero(q)][v];
        q &= q-1;
    }
    return result;
}

int coset_rank(unsigned q) { return std::min(ranks[q], ranks[q^1]); }

void register_target(unsigned t, unsigned q) {
    std::array<unsigned,3> cosets{t & ~1u, q & ~1u, (t^q) & ~1u};
    unsigned strong = 0;
    for (auto word : cosets) {
        int r = coset_rank(word);
        if (r < 4) return;
        strong += r == 6;
    }
    if (strong < 2) return;
    // The radical of x0*x1 has its first two coordinates zero.
    for (unsigned v = 4; v < 128; v += 4)
        if (!derivative(t,v) && !derivative(q,v)) return;
    std::sort(cosets.begin(),cosets.end());
    targets.emplace(cosets[0],cosets[1]);
}

Table reduce(Table word, const Tables& prior) {
    Table best = word;
    for (auto a : prior) best = std::min(best,word^a);
    return best;
}

void last_gate(int used, Table h, Table j, Table t) {
    // A final product can introduce at most two input-linear directions.
    if (used < 5) return;
    Tables wires{mobius(first),mobius(h),mobius(j),mobius(t)};
    auto corrections = span({h,j});
    auto low = span({first,t});
    std::set<Table> returns;
    auto visit = [&](int, Table value) {
        Table f = mobius(value) & (higher | quadratic);
        for (auto c : corrections) if (!((f^c) & higher)) {
            auto q = reduce(f^c,low);
            if (returns.insert(q).second) register_target(shadow(t),shadow(q));
            return;
        }
    };
    if (used == 7) {
        products(used,wires,visit);
    } else if (used == 6) {
        // The final target is essential in seven directions, so one direction
        // must be fresh. Keep every possible nonlinear supplement in each factor.
        Tables old(inputs.begin(),inputs.begin()+6);
        old.insert(old.end(),wires.begin(),wires.end());
        auto factors = span(old);
        for (auto p : span(wires)) for (auto q : factors) visit(7,(inputs[6]^p) & q);
    } else {
        auto nonlinear = span(wires);
        for (auto p : nonlinear) for (auto q : nonlinear) visit(7,(inputs[5]^p) & (inputs[6]^q));
    }
}

void quadratic_fourth(int used, Table h, Table j) {
    auto high = span({h,j});
    States returns;
    products(used,{mobius(first),mobius(h),mobius(j)},[&](int u, Table value) {
        if (u < 5) return;
        Table f = mobius(value) & (higher | quadratic);
        for (auto c : high) if (!((f^c) & higher)) {
            Table t = std::min(f^c,f^c^first);
            if (coset_rank(shadow(t)) >= 4) returns.emplace(u,t);
            return;
        }
    });
    for (auto [u,t] : returns) last_gate(u,h,j,t);
}

void high_fourth(int used, Table h, Table t) {
    auto old = span({first,h,t});
    States births;
    products(used,{mobius(first),mobius(h),mobius(t)},[&](int u, Table value) {
        if (u < 5) return;
        Table f = mobius(value) & (higher | quadratic);
        if ((f & higher) && ((f^h) & higher)) births.emplace(u,reduce(f,old));
    });
    for (auto [u,j] : births) last_gate(u,h,j,t);
}

void third_gate(int used, Table h) {
    auto old = span({first,h});
    States highs, lows;
    products(used,{mobius(first),mobius(h)},[&](int u, Table value) {
        Table f = mobius(value) & (higher | quadratic);
        for (auto c : {Table(0),h}) if (!((f^c) & higher)) {
            Table t = std::min(f^c,f^c^first);
            if (coset_rank(shadow(t)) >= 4) lows.emplace(u,t);
            return;
        }
        highs.emplace(u,reduce(f,old));
    });
    for (auto [u,j] : highs) quadratic_fourth(u,h,j);
    for (auto [u,t] : lows) high_fourth(u,h,t);
}
} // namespace

int main() {
    prepare();
    States seconds;
    products(2,{mobius(first)},[&](int u, Table value) {
        auto f = mobius(value) & (higher | quadratic);
        if (f & higher) seconds.emplace(u,std::min(f,f^first));
    });
    check(seconds.size() == 7,"second gate normalization");
    for (auto [u,h] : seconds) third_gate(u,h);
    for (auto [a,b] : targets) std::cout << a << ' ' << b << '\n';
    check(targets.size() == 11592,"terminal five-gate space count");
}
