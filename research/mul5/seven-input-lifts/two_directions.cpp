// Check all normalized rank-two high histories through their fifth independent
// AND. Only triples whose seven nonzero combinations have polar rank six are
// considered. This checker has no search budget or random branching.
#include "boolean.hpp"
#include <iostream>
#include <fstream>
#include <iomanip>
#include <map>
#include <set>

using State = std::pair<int, Table>;  // used input coordinates, ANF representative

template<class Visit>
void products(int used, const Tables& gates, Visit visit) {
    Tables rows(inputs.begin(), inputs.begin()+used);
    rows.insert(rows.end(), gates.begin(), gates.end());
    auto words = span(rows), nonlinear = span(gates);
    // Zero fresh linear parts. Complementing factors or changing the basis of
    // a factor plane changes its product only by old wires.
    for (unsigned a = 1; a < words.size(); ++a)
        for (unsigned b = a+1; b < words.size(); ++b)
            if (b < (a^b)) visit(used, words[a] & words[b]);
    // One fresh part can be a new coordinate, with the other factor old.
    if (used < 7)
        for (auto p : nonlinear) for (unsigned b = 1; b < words.size(); ++b)
            visit(used+1, (inputs[used]^p) & words[b]);
    // Two independent fresh parts can both be new coordinates.
    if (used < 6)
        for (auto p : nonlinear) for (auto q : nonlinear)
            visit(used+2, (inputs[used]^p) & (inputs[used+1]^q));
}

static Table representative(Table w, const Tables& old) {
    auto best = ~Table(0);
    for (auto v : old) best = std::min(best, mobius(w^v) & (quadratic|higher));
    return best;
}

static std::set<State> returns(int used, const Tables& gates, const Tables& target_anf) {
    const auto target = span(target_anf);
    std::map<Table, Table> corrections;
    for (auto h : span({gates[1], gates[2]})) {
        auto coeff = mobius(h);
        corrections.emplace(coeff & higher, coeff & quadratic);
    }
    check(corrections.size() == 4, "dependent high directions");
    auto first = mobius(gates[0]) & quadratic;
    std::set<State> result;
    products(used, gates, [&](int coordinates, Table w) {
        auto coeff = mobius(w);
        auto found = corrections.find(coeff & higher);
        if (found == corrections.end()) return;
        auto pure = (coeff & quadratic) ^ found->second;
        // The quadratic surplus is exactly the first product. Up to earlier
        // target components these are both possible new target directions.
        for (auto q : {pure, pure^first}) {
            auto best = q;
            bool admissible = true;
            for (auto t : target) {
                if (polar_rank(q^t) != 6) { admissible = false; break; }
                best = std::min(best,q^t);
            }
            if (admissible) result.emplace(coordinates, best);
        }
    });
    return result;
}

int main(int argc, char** argv) {
    check(argc == 2, "usage: two_directions MANIFEST");
    std::ofstream manifest(argv[1]);
    check(bool(manifest), "cannot open four-gate manifest");
    manifest << std::hex << std::setfill('0');
    const Table first = inputs[0] & inputs[1];
    std::set<State> seconds;
    products(2, {first}, [&](int u, Table w) {
        if (mobius(w) & higher) seconds.emplace(u, representative(w, {0,first}));
    });
    unsigned third_count = 0, fourth_count = 0, fifth_count = 0;
    for (auto [used, second_anf] : seconds) {
        Table second = mobius(second_anf);
        const auto prior = span({first, second});
        std::set<State> thirds;
        products(used, {first,second}, [&](int u, Table w) {
            Table high = mobius(w) & higher;
            if (high && high != (second_anf & higher)) {
                thirds.emplace(u, representative(w, prior));
                return;
            }
            // A quadratic return at gate three would already have to contain
            // a full-rank target word, allowing every prior-wire correction.
            for (auto correction : prior) {
                auto coeff = mobius(w^correction);
                check((coeff & higher) || polar_rank(coeff & quadratic) != 6,
                      "early full-rank return");
            }
        });
        third_count += thirds.size();
        for (auto [u, third_anf] : thirds) {
            Tables gates{first,second,mobius(third_anf)};
            for (auto [v, q] : returns(u, gates, {})) {
                ++fourth_count;
                for (auto f : {mobius(first), second_anf, third_anf, q})
                    manifest << std::setw(16) << std::uint64_t(f >> 64)
                             << std::setw(16) << std::uint64_t(f) << ' ';
                manifest << '\n';
                gates.push_back(mobius(q));
                fifth_count += returns(v, gates, {q}).size();
                gates.pop_back();
            }
        }
    }
    manifest.close();
    check(bool(manifest), "writing four-gate manifest");
    check(seconds.size() == 7 && third_count == 1803 && fourth_count == 1938 && !fifth_count,
          "rank-two history census mismatch");
    std::cout << "Rank-two histories: 7 second gates, 1803 third states, "
                 "1938 first rank-six returns, 0 second rank-six returns.\n";
}
