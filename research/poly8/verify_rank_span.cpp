// Independently decide the finite input pools by raw residue subsets and direct target containment.
// Scope ends at the supplied pools, targets, and budgets. This checker uses no greedy quotient order.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;

struct LowBasis {
    Word pivot[64]{};
    unsigned rank = 0;

    Word remainder(Word value) const {
        Word todo = value;
        while (todo) {
            unsigned j = std::countr_zero(todo);
            value ^= pivot[j];
            todo = value & (~Word{1} << j);
        }
        return value;
    }

    void insert(Word value) {
        value = remainder(value);
        if (value) {
            pivot[std::countr_zero(value)] = value;
            ++rank;
        }
    }
};

struct Check {
    std::vector<Word> goals, residues;
    std::vector<std::vector<Word>> pools;
    unsigned extra = 0, required = 0;
    std::uint64_t checked = 0;

    bool visit(std::size_t next, unsigned depth, const LowBasis& span) {
        if (depth == extra) {
            ++checked;
            std::size_t count = pools[0].size();
            std::vector<std::size_t> occupied;
            for (std::size_t i = 1; i < residues.size(); ++i) {
                if (span.remainder(residues[i]) == 0) {
                    count += pools[i].size();
                    occupied.push_back(i);
                }
            }
            if (count < required) return false;
            LowBasis products;
            for (Word matrix : pools[0]) products.insert(matrix);
            for (std::size_t i : occupied)
                for (Word matrix : pools[i]) products.insert(matrix);
            return std::all_of(goals.begin(), goals.end(),
                               [&](Word h) { return products.remainder(h) == 0; });
        }
        for (std::size_t i = next; i + (extra-depth) <= residues.size(); ++i) {
            LowBasis more = span;
            more.insert(residues[i]);
            if (more.rank != depth && visit(i+1, depth+1, more)) return true;
        }
        return false;
    }
};

int main() try {
    std::string label;
    unsigned goals, count, budget;
    Word cap;
    while (std::cin >> label >> goals >> count >> budget >> cap) {
        if (cap) throw std::runtime_error("the independent checker requires an exhaustive input");
        Check work;
        LowBasis target, whole;
        for (unsigned i = 0; i < goals; ++i) {
            Word h;
            if (!(std::cin >> h)) throw std::runtime_error("missing target");
            work.goals.push_back(h);
            target.insert(h);
        }
        std::map<Word, std::vector<Word>> groups;
        groups[0];
        for (unsigned i = 0; i < count; ++i) {
            Word p;
            if (!(std::cin >> p)) throw std::runtime_error("missing product");
            groups[target.remainder(p)].push_back(p);
            whole.insert(p);
        }
        for (auto& [residue, products] : groups) {
            work.residues.push_back(residue);
            work.pools.push_back(std::move(products));
        }
        work.required = std::min(budget, whole.rank);
        bool feasible = target.rank == 0;
        if (target.rank && target.rank <= work.required) {
            work.extra = work.required - target.rank;
            feasible = work.visit(1, 0, {});
        }
        std::cout << label << (feasible ? " FOUND" : " EXCLUDED")
                  << " independent_leaves=" << work.checked << '\n';
    }
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
