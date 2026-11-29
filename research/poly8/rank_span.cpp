#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;

struct Basis {
    Word rows[64]{};
    int rank = 0;

    bool add(Word x) {
        while (x) {
            int i = std::bit_width(x) - 1;
            if (!rows[i]) {
                rows[i] = x;
                ++rank;
                return true;
            }
            x ^= rows[i];
        }
        return false;
    }

    Word reduce(Word x) const {
        for (int i = 63; i >= 0; --i)
            if ((x >> i) & 1) x ^= rows[i];
        return x;
    }
};

struct Group {
    Word residue = 0;
    std::vector<int> indices;
};

struct Enumerator {
    int target_rank = 0, extra = 0;
    Word max_leaves = 0;
    Word leaves = 0, dense = 0, branches = 0;
    bool limited = false, enumerate_all = false;
    std::vector<std::vector<int>> all_members;
    std::vector<Word> targets, candidates;
    std::vector<Group> groups;
    std::unordered_map<Word, int> group_indices;
    std::vector<int> solution;

    Enumerator(std::vector<Word> wanted, std::vector<Word> pool, int budget, Word cap, bool all_solutions)
        : max_leaves(cap), enumerate_all(all_solutions), targets(std::move(wanted)), candidates(std::move(pool)) {
        Basis h, all;
        for (Word x : targets) h.add(x);
        for (Word p : candidates) all.add(p);
        target_rank = h.rank;
        extra = std::min(budget, all.rank) - target_rank;

        std::map<Word, std::vector<int>> by_residue;
        by_residue[0];
        for (int i = 0; i < int(candidates.size()); ++i)
            by_residue[h.reduce(candidates[i])].push_back(i);
        for (auto& [key, indices] : by_residue) {
            group_indices.emplace(key, groups.size());
            groups.push_back({key, std::move(indices)});
        }
    }

    bool leaf(const std::vector<int>& contained, int available) {
        if (max_leaves && leaves == max_leaves) {
            limited = true;
            return true;
        }
        ++leaves;
        if (available < target_rank + extra) return false;
        ++dense;
        Basis span;
        std::vector<int> used;
        for (int group : contained)
            for (int index : groups[group].indices)
                if (span.add(candidates[index])) used.push_back(index);
        if (span.rank < target_rank + extra) return false;
        // The ambient span has exactly this dimension and contains every target.
        for (Word h : targets)
            if (span.reduce(h)) throw std::logic_error("span dimension invariant");
        if (enumerate_all) {
            std::vector<int> members;
            for (int group : contained)
                members.insert(members.end(), groups[group].indices.begin(), groups[group].indices.end());
            std::sort(members.begin(), members.end());
            all_members.push_back(std::move(members));
            return false;
        }
        solution = std::move(used);
        return true;
    }

    bool search(int next, int depth, int available,
                std::vector<Word>& quotient, std::vector<int>& contained) {
        if (depth == extra) return leaf(contained, available);
        int old_size = quotient.size();
        int old_members = contained.size();
        for (int i = next; i < int(groups.size()); ++i) {
            if (int(groups.size()) - i < extra - depth) break;
            ++branches;
            int count = available;
            bool canonical = true;
            for (int j = 0; j < old_size; ++j) {
                Word v = quotient[j] ^ groups[i].residue;
                auto it = group_indices.find(v);
                if (it != group_indices.end()) {
                    int group = it->second;
                    // If this half meets the old span, zero appears and rejects it here.
                    // Otherwise the new greedy pivot must be its least occupied class.
                    if (group < i) {
                        canonical = false;
                        break;
                    }
                    contained.push_back(group);
                    count += groups[group].indices.size();
                }
                quotient.push_back(v);
            }
            if (canonical && search(i+1, depth+1, count, quotient, contained)) return true;
            quotient.resize(old_size);
            contained.resize(old_members);
        }
        return false;
    }
};

int main(int argc, char** argv) try {
    const bool all = argc == 2 && std::string(argv[1]) == "--all";
    if (argc > 2 || (argc == 2 && !all)) throw std::runtime_error("usage: rank_span [--all]");
    std::string label;
    int target_count, candidate_count, budget;
    Word cap;
    while (std::cin >> label >> target_count >> candidate_count >> budget >> cap) {
        if (target_count < 0 || candidate_count < 0 || budget < 0 || budget > 25)
            throw std::runtime_error("invalid problem header");
        std::vector<Word> targets(target_count), candidates(candidate_count);
        for (Word& x : targets)
            if (!(std::cin >> x)) throw std::runtime_error("missing target");
        for (Word& p : candidates)
            if (!(std::cin >> p)) throw std::runtime_error("missing candidate");
        Enumerator work(std::move(targets), std::move(candidates), budget, cap, all);
        auto start = std::chrono::steady_clock::now();
        if (work.extra >= 0) {
            if (!work.target_rank) {
                std::cout << label << " TRIVIAL" << std::endl;
                continue;
            }
            std::vector<Word> quotient{0};
            std::vector<int> contained{0};
            work.search(1, 0, work.groups[0].indices.size(), quotient, contained);
        }
        for (const auto& members : work.all_members) {
            std::cout << label << " SPACE indices";
            for (int index : members) std::cout << ' ' << index;
            std::cout << '\n';
        }
        std::cout << label << ' '
                  << (work.limited ? "LIMIT" : (work.solution.empty() && work.all_members.empty()) ? "EXCLUDED" : "FOUND")
                  << " target=" << work.target_rank << " extra=" << work.extra
                  << " classes=" << work.groups.size()-1 << " leaves=" << work.leaves
                  << " dense=" << work.dense << " spaces=" << work.all_members.size() << " branches=" << work.branches
                  << " seconds=" << std::chrono::duration<double>(
                      std::chrono::steady_clock::now() - start).count();
        if (!work.solution.empty()) {
            std::cout << " indices";
            for (int i : work.solution) std::cout << ' ' << i;
        }
        std::cout << std::endl;
    }
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
