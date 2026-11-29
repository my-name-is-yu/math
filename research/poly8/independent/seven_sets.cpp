// Exhaust the seven-term set problem using the restriction inequalities.
// Compile with -O3 -std=c++20. Read the output of seven_bounds.py on stdin.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
struct Set {
    Word lo{}, hi{};
    friend bool operator==(Set, Set) = default;
    friend bool operator<(Set x, Set y) {
        return x.hi != y.hi ? x.hi < y.hi : x.lo < y.lo;
    }
    Set operator|(Set y) const { return {lo | y.lo, hi | y.hi}; }
    Set operator&(Set y) const { return {lo & y.lo, hi & y.hi}; }
    Set without(Set y) const { return {lo & ~y.lo, hi & ~y.hi}; }
    void add(int x) { (x < 64 ? lo : hi) |= Word{1} << (x % 64); }
    bool has(int x) const { return ((x < 64 ? lo : hi) >> (x % 64)) & 1; }
    int count() const { return std::popcount(lo) + std::popcount(hi); }
    bool empty() const { return !(lo | hi); }
    int take() {
        Word& v = lo ? lo : hi;
        int x = std::countr_zero(v) + (lo ? 0 : 64);
        v &= v - 1;
        return x;
    }
};

using Quad = std::array<int,4>;
using Perm = std::array<int,128>;

static Set bad1, bad2[128], bad3[128][128], bad4[128][128][128];

void register_capacity(int cap, Set points) {
    // With cap=k, every k-tuple chosen in points forbids all other members.
    if (cap == 0) {
        bad1 = bad1 | points;
        return;
    }
    for (Set as = points; !as.empty();) {
        int a = as.take();
        if (cap == 1) {
            bad2[a] = bad2[a] | points;
            continue;
        }
        for (Set bs = as; !bs.empty();) {
            int b = bs.take();
            if (cap == 2) {
                bad3[a][b] = bad3[b][a] = bad3[a][b] | points;
                continue;
            }
            for (Set cs = bs; !cs.empty();) {
                int c = cs.take();
                // In queries a,b,c may be in any order.
                Set m = bad4[a][b][c] | points;
                bad4[a][b][c] = bad4[b][a][c] = bad4[a][c][b] =
                    bad4[c][a][b] = bad4[b][c][a] = bad4[c][b][a] = m;
            }
        }
    }
}

struct Search {
    std::array<int,17> prefix{};
    unsigned long long nodes{};

    Set after(int end, int x, Set remaining) {
        Set blocked = bad2[x];
        for (int i = 0; i < end; ++i) {
            int a = prefix[i];
            blocked = blocked | bad3[x][a];
            for (int j = 0; j < i; ++j)
                blocked = blocked | bad4[x][a][prefix[j]];
        }
        prefix[end] = x;
        return remaining.without(blocked);
    }

    void extend(int length, Set remaining) {
        ++nodes;
        int need = 17 - length;
        if (need == 0)
            throw std::runtime_error("a surviving 17-set contradicts the anticipated exclusion");
        while (remaining.count() >= need) {
            int x = remaining.take();
            Set future = after(length, x, remaining);
            if (future.count() >= need - 1)
                extend(length + 1, future);
        }
    }

    bool seed(Set s, Set pool, Set &remaining) {
        remaining = pool;
        int n = 0;
        while (!s.empty()) {
            int v = s.take();
            if (!remaining.has(v)) return false;
            Set point;
            point.add(v);
            remaining = after(n++, v, remaining.without(point));
        }
        return true;
    }
};

static void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

int main() {
    int nr, ng;
    require(bool(std::cin >> nr), "missing bound table");
    for (int i = 0; i < nr; ++i) {
        int c;
        Set e;
        require(bool(std::cin >> c >> e.hi >> e.lo) && c >= 0 && c <= 3, "invalid capacity");
        register_capacity(c,e);
    }
    require(bool(std::cin >> ng) && ng == 6, "missing symmetry group");
    std::vector<Perm> group(ng);
    for (Perm& perm : group)
        for (int& v : perm)
            require(bool(std::cin >> v) && v >= 0 && v < 128, "invalid group action");
    Set pool;
    for (int x = 2; x < 127; ++x)
        if (x != 64 && !bad1.has(x)) pool.add(x);
    Search search;
    std::set<Quad> allowed, reps;
    std::set<std::array<int,3>> triples;
    for (Set aa = pool; !aa.empty();) {
        int a = aa.take();
        for (Set bb = aa; !bb.empty();) {
            int b = bb.take(), t = a ^ b;
            Set pair; pair.add(a); pair.add(b);
            Set remaining;
            if (!search.seed(pair,pool,remaining)) continue;
            if (b < t && remaining.has(t)) triples.insert({a,b,t});
            for (Set cc = bb & remaining; !cc.empty();) {
                int c = cc.take(), d = t ^ c;
                if (c < d && search.after(2,c,remaining).has(d)) allowed.insert({a,b,c,d});
            }
        }
    }
    require(triples == std::set<std::array<int,3>>{{54,91,109}}, "unexpected additive triples");
    require(allowed.size() == 1004, "unexpected additive quadruples");
    for (const Quad& q : allowed) {
        Quad rep = q;
        for (const Perm& perm : group) {
            Quad image;
            std::transform(q.begin(), q.end(), image.begin(), [&](int v){ return perm[v]; });
            std::sort(image.begin(), image.end());
            require(allowed.contains(image), "group does not preserve a quadruple");
            rep = std::min(rep,image);
        }
        reps.insert(rep);
    }
    require(reps.size() == 187, "unexpected orbit count");
    std::cout << "1 additive triple, " << allowed.size() << " quadruples in "
              << reps.size() << " orbits\n" << std::flush;

    std::vector<Set> qs;
    for (auto q : allowed) {
        Set s;
        for (int x : q) s.add(x);
        qs.push_back(s);
    }

    // At least two of the eight quadruples intersect. It suffices to choose
    // the first from the orbit representatives. Then retain one union per
    // orbit, independently of the ordering of its constituent quadruples.
    std::set<Set> seeds;
    for (const Quad& q : reps) {
        Set first;
        for (int v : q) first.add(v);
        for (Set second : qs) {
            if (first == second || (first & second).empty()) continue;
            Set remaining, s = first | second;
            if (!search.seed(s, pool, remaining)) continue;
            Set smallest = s;
            for (const Perm& perm : group) {
                Set image;
                for (Set tmp = s; !tmp.empty();) image.add(perm[tmp.take()]);
                smallest = std::min(image, smallest);
            }
            seeds.insert(smallest);
        }
    }
    std::cout << "canonical intersecting seeds: " << seeds.size() << "\n" << std::flush;
    for (Set s : seeds) {
        Set remaining;
        require(search.seed(s,pool,remaining), "invalid canonical seed");
        search.extend(s.count(),remaining);
    }
    std::cout << "Exhausted " << search.nodes << " completion nodes; 0 feasible 17-sets.\n";
}
