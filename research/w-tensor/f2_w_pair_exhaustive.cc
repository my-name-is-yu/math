// Generates minima for candidate W-square spans over F2.
// Finite enumeration only. The independent RREF checker verifies the table.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <queue>
#include <set>
#include <vector>
using std::array;
using std::vector;
using Mask = int;

vector<Mask> products() {
    vector<Mask> out;
    for (int a = 1; a <= 3; ++a)
        for (int b = 1; b <= 3; ++b)
            for (int c = 1; c <= 3; ++c) {
                Mask atom = 0;
                for (int i = 0; i < 8; ++i) {
                    if (((a >> (i >> 2)) & 1) &&
                        ((b >> ((i >> 1) & 1)) & 1) &&
                        ((c >> (i & 1)) & 1)) {
                        atom |= 1 << i;
                    }
                }
                assert(atom != 0);
                out.push_back(atom);
            }
    std::sort(out.begin(), out.end());
    assert(std::adjacent_find(out.begin(), out.end()) == out.end());
    return out;
}

// Result need not be sorted. Each vector is indexed by its binary coefficients.
vector<Mask> extend(const vector<Mask>& space, Mask v) {
    if (std::find(space.begin(), space.end(), v) != space.end()) return space;
    vector<Mask> result = space;
    for (Mask u : space) result.push_back(u ^ v);
    return result;
}

array<int, 256> ranks(const vector<Mask>& atoms) {
    array<int, 256> distance;
    distance.fill(-1);
    distance[0] = 0;
    std::queue<Mask> next;
    next.push(0);
    while (!next.empty()) {
        Mask u = next.front();
        next.pop();
        for (Mask v : atoms) {
            if (distance[u ^ v] >= 0) continue;
            distance[u ^ v] = distance[u] + 1;
            next.push(u ^ v);
        }
    }
    for (int d : distance) assert(d >= 0);
    return distance;
}

std::set<vector<Mask>> relevant_spans(int p, Mask w, const vector<Mask>& atoms) {
    std::set<vector<Mask>> spans;
    std::function<void(int, const vector<Mask>&)> visit;
    visit = [&](int first, const vector<Mask>& space) {
        if (int(space.size()) == (1 << p)) {
            if (std::find(space.begin(), space.end(), w) != space.end()) {
                auto sorted = space;
                std::sort(sorted.begin(), sorted.end());
                spans.insert(sorted);
            }
            return;
        }
        for (int i = first; i < int(atoms.size()); ++i) {
            auto next = extend(space, atoms[i]);
            if (next.size() > space.size()) visit(i + 1, next);
        }
    };
    visit(0, {0});
    return spans;
}

int optimum(const vector<Mask>& allowed, Mask w, const array<int, 256>& rank,
            std::uint64_t& assignments) {
    vector<Mask> basis_span{0}, nonbasis;
    for (Mask a : allowed) {
        auto bigger = extend(basis_span, a);
        if (bigger.size() == basis_span.size()) nonbasis.push_back(a);
        else basis_span = bigger;
    }
    int dim = 0;
    for (auto size = basis_span.size(); size > 1; size >>= 1) ++dim;
    assert(dim <= 4);
    array<int, 256> coordinates;
    coordinates.fill(-1);
    for (int i = 0; i < int(basis_span.size()); ++i) coordinates[basis_span[i]] = i;
    assert(coordinates[w] >= 0);
    array<Mask, 4> required{};
    for (int i = 0; i < dim; ++i) {
        if ((coordinates[w] >> i) & 1) required[i] = w;
    }
    int best = 1 << 16;
    std::function<void(int, int)> assign;
    assign = [&](int i, int cost) {
        if (i == int(nonbasis.size())) {
            for (int j = 0; j < dim; ++j) cost += rank[required[j]];
            best = std::min(best, cost);
            ++assignments;
            return;
        }
        auto coord = coordinates[nonbasis[i]];
        assert(coord > 0);
        for (int candidate = 0; candidate < 256; ++candidate) {
            for (int j = 0; j < dim; ++j)
                if ((coord >> j) & 1) required[j] ^= candidate;
            assign(i + 1, cost + rank[candidate]);
            for (int j = 0; j < dim; ++j)
                if ((coord >> j) & 1) required[j] ^= candidate;
        }
    };
    assign(0, 0);
    return best;
}

int main(int argc, char **argv) {
    std::ofstream certificate;
    if (argc == 2) {
        certificate.open(argv[1]);
        assert(certificate);
    } else {
        assert(argc == 1);
    }
    constexpr Mask w = (1 << 1) | (1 << 2) | (1 << 4);
    auto atoms = products();
    auto rank = ranks(atoms);
    assert(rank[w] == 3);
    int best = 1 << 16;
    for (int p : {3, 4}) {
        const auto spans = relevant_spans(p, w, atoms);
        std::uint64_t assignments = 0;
        std::map<int, int> histogram;
        int minimum = 1 << 16;
        for (const auto& space : spans) {
            vector<Mask> allowed;
            std::set_intersection(space.begin(), space.end(), atoms.begin(), atoms.end(),
                                  std::back_inserter(allowed));
            ++histogram[int(allowed.size())];
            const int cost = optimum(allowed, w, rank, assignments);
            minimum = std::min(minimum, cost);
            if (certificate.is_open()) {
                certificate << p << ' ' << cost;
                for (Mask value : space) certificate << ' ' << value;
                certificate << '\n';
            }
        }
        best = std::min(minimum, best);
        std::cout << "dimension " << p << ", spans " << spans.size()
                  << ", assignments " << assignments << ", minimum " << minimum << ", atoms:";
        for (const auto& [count, number] : histogram) {
            std::cout << ' ' << count << ':' << number;
        }
        std::cout << '\n';
    }
    assert(best == 9);
    std::cout << "rank F2 W_3 ⊗ W_3 = " << best << '\n';
}
