// Products modulo old wires under changes of the as-yet unused input coordinates.
#pragma once
#include "boolean.hpp"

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
