// Read six 28-bit quadratic symbols per row. Output a flat cover of at most
// eight linear products, or "-". Used only to construct the chart certificate.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

struct Space {
    std::array<int, 28> rows{};
    int rank = 0;
    int reduce(int v) const {
        for (int i = 27; i >= 0; --i)
            if ((v >> i) & 1) v ^= rows[i];
        return v;
    }
    bool add(int v) {
        v = reduce(v);
        if (!v) return false;
        rows[std::bit_width(static_cast<unsigned>(v)) - 1] = v;
        ++rank;
        return true;
    }
};

int wedge(int a, int b) {
    int v = 0, k = 0;
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j, ++k)
            v |= ((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k;
    return v;
}

using Products = std::unordered_map<int, std::pair<int, int>>;

std::vector<int> cover(const std::array<int, 6>& targets, const Products& blades) {
    Space target;
    for (int t : targets) target.add(t);
    if (target.rank != 6) throw std::runtime_error("target dimension");
    Space inside;
    std::vector<int> chosen;
    std::unordered_map<int, std::vector<int>> groups;
    // Sorted words give reproducible choices independent of hash iteration order.
    std::set<int> ordered;
    for (auto const& [word, masks] : blades) ordered.insert(word);
    for (int word : ordered) {
        int id = target.reduce(word);
        if (id) groups[id].push_back(word);
        else if (inside.add(word)) chosen.push_back(word);
    }
    if (inside.rank >= 4) {
        std::array<int, 8> core{};
        for (unsigned i = 1; i < 8; ++i)
            core[i] = core[i & (i-1)] ^ targets[std::countr_zero(i)];
        for (int i = 3; i < 6; ++i) {
            if (!inside.reduce(targets[i])) continue;
            bool found = false;
            for (int b : ordered) {
                for (int d : core) {
                    int c = b ^ d ^ targets[i];
                    if (blades.contains(c)) {
                        for (int z : {b, c}) if (inside.add(z)) chosen.push_back(z);
                        found = true;
                        break;
                    }
                }
                if (found) break;
            }
            if (!found) throw std::runtime_error("missing two-product return");
        }
        if (chosen.size() > 8) throw std::runtime_error("long cover");
        return chosen;
    }
    if (inside.rank != 3) throw std::runtime_error("unexpected internal dimension");
    std::vector<int> ids, heavy;
    for (auto const& [id, words] : groups) ids.push_back(id);
    std::sort(ids.begin(), ids.end());
    for (int id : ids) {
        Space line = inside;
        std::vector<int> independent;
        for (int word : groups[id])
            if (line.add(word)) independent.push_back(word);
        if (line.rank == 7) {
            chosen.insert(chosen.end(), independent.begin(), independent.end());
            return chosen;
        }
        groups[id] = independent;
        if (independent.size() >= 2) heavy.push_back(id);
    }
    // Three cosets must add five dimensions. If the largest adds two,
    // at least two cosets add two; if it adds three, the rest can be single.
    for (int a : heavy) {
        const auto& A = groups.at(a);
        for (int b : (A.size() >= 3 ? ids : heavy)) {
            if (a == b) continue;
            const auto& B = groups.at(b);
            auto c = groups.find(a ^ b);
            const auto* C = c == groups.end() ? nullptr : &c->second;
            if (A.size()+B.size()+(C ? C->size() : 0) < 5) continue;
            Space plane = inside;
            auto result = chosen;
            for (const auto* words : {&A, &B, C})
                if (words) for (int w : *words)
                    if (plane.add(w)) result.push_back(w);
            if (plane.rank == 8) return result;
        }
    }
    return {};
}

int main() {
    Products blades;
    for (int a = 1; a < 256; ++a)
        for (int b = a+1; b < 256; ++b)
            if ((a ^ b) > b) blades.emplace(wedge(a,b), std::pair{a,b});
    std::array<int, 6> targets;
    while (std::cin >> targets[0]) {
        for (int i = 1; i < 6; ++i)
            if (!(std::cin >> targets[i])) throw std::runtime_error("truncated row");
        auto words = cover(targets, blades);
        if (words.empty()) std::cout << "-";
        else for (int w : words) {
            auto [a,b] = blades.at(w);
            std::cout << a << ' ' << b << ' ';
        }
        std::cout << '\n';
    }
}
