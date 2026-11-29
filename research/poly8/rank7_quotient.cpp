// Decide whether the output slices of a restricted convolution fit in a space
// spanned by r rank-one matrices. Search is over full, independent left/right
// factors. LIMIT is a checkpoint only; it certifies no lower bound.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;

struct Basis {
    std::array<Word, 64> pivots{};
    unsigned size = 0;
    Word reduce(Word value) const {
        for (int j = std::bit_width(value); j-- > 0;)
            if ((value >> j) & 1) value ^= pivots[j];
        return value;
    }
    bool add(Word value) {
        value = reduce(value);
        if (!value) return false;
        pivots[std::bit_width(value)-1] = value;
        ++size;
        return true;
    }
};

struct Class { Word key; int weight; };

struct Extension {
    int budget;
    Word limit;
    Word work = 0, dense = 0;
    bool limited = false;
    std::unordered_map<Word, std::vector<Word>> points;
    int base_rank = 0;
    std::vector<Word> selected;

    bool charge() {
        if (limit && work >= limit) limited = true;
        if (!limited) ++work;
        return !limited;
    }

    bool spans() {
        ++dense;
        Basis total;
        std::vector<Word> space{0};
        for (Word a : selected) {
            const auto length = space.size();
            for (std::size_t i = 0; i < length; ++i) space.push_back(space[i]^a);
        }
        for (Word key : space) {
            auto group = points.find(key);
            if (group != points.end())
                for (Word point : group->second) total.add(point);
        }
        return base_rank + int(total.size) == budget;
    }

    bool search(std::vector<Class>& classes, int missing, int depth) {
        if (!depth) return missing <= 0 && spans();
        std::sort(classes.begin(), classes.end(), [](Class a, Class b) {
            return a.weight != b.weight ? a.weight > b.weight : a.key < b.key;
        });
        std::unordered_map<Word,int> weight;
        if (depth >= 2)
            for (auto item : classes) weight[item.key] = item.weight;
        const int slots = (1 << depth)-1;
        for (std::size_t i=0; i<classes.size(); ++i) {
            auto a = classes[i];
            if (slots*a.weight < missing || !charge()) break;
            selected.push_back(a.key);
            if (depth == 1) {
                if (spans()) return true;
            } else if (depth == 2) {
                // The three nonzero cosets are a, b, a+b. Try their two
                // heaviest occupied cosets first; the third may be empty.
                for (std::size_t j=i+1; j<classes.size(); ++j) {
                    auto b = classes[j];
                    if (2*b.weight < missing-a.weight || !charge()) break;
                    auto third = weight.find(a.key ^ b.key);
                    const int w = third == weight.end() ? 0 : third->second;
                    if (w > b.weight || a.weight+b.weight+w < missing) continue;
                    selected.push_back(b.key);
                    if (spans()) return true;
                    selected.pop_back();
                }
            } else {
                std::vector<Class> next;
                next.reserve(classes.size());
                for (auto b : classes) {
                    if (b.key == a.key) continue;
                    const Word other = a.key ^ b.key;
                    auto partner = weight.find(other);
                    if (partner != weight.end() && other < b.key) continue;
                    const int w = b.weight + (partner == weight.end() ? 0 : partner->second);
                    next.push_back({std::min(other,b.key),w});
                }
                if (search(next, missing-a.weight, depth-1)) return true;
            }
            selected.pop_back();
            if (limited) break;
        }
        return false;
    }

    bool decide(unsigned left, const Basis& target) {
        if (budget >= int(left*7)) return true;
        if (budget < int(target.size)) return false;
        Basis zero;
        for (unsigned u=1; u<(1u<<left); ++u)
            for (unsigned v=1; v<128; ++v) {
                Word matrix = 0;
                for (unsigned i=0; i<left; ++i)
                    if ((u>>i)&1) matrix |= Word(v)<<(7*i);
                const auto key = target.reduce(matrix);
                points[key].push_back(matrix);
                if (!key) zero.add(matrix);
            }
        base_rank = zero.size;
        std::vector<Class> classes;
        for (auto& [key, list] : points) {
            Basis group;
            for (Word point : list) group.add(zero.reduce(point));
            list.clear();
            for (Word pivot : group.pivots) if (pivot) list.push_back(pivot);
            if (key) classes.push_back({key, int(group.size)});
        }
        const int depth = budget - int(target.size);
        if (depth > 6) throw std::runtime_error("quotient depth exceeds supported bound");
        return search(classes, budget-base_rank, depth);
    }
};

int main(int argc, char** argv) try {
    if (argc != 2) throw std::runtime_error("pass a work limit (zero for exhaustive)");
    const Word limit = std::stoull(argv[1]);
    unsigned id, left, rows;
    int budget;
    while (std::cin >> id >> left >> rows >> budget) {
        // Thirteen convolution slices plus one designated product.
        if (left<1 || left>7 || rows>14 || budget<0 || budget>49)
            throw std::runtime_error("invalid problem dimensions");
        Basis target;
        for (unsigned i=0; i<rows; ++i) {
            Word x;
            if (!(std::cin >> x) || (x>>(7*left))) throw std::runtime_error("invalid output slice");
            target.add(x);
        }
        Extension solver{budget,limit};
        const bool found = solver.decide(left,target);
        std::cout << id << ' ' << budget << ' '
                  << (found ? "FOUND" : solver.limited ? "LIMIT" : "NO") << ' '
                  << solver.work << ' ' << solver.dense << std::endl;
    }
    if (!std::cin.eof()) throw std::runtime_error("invalid instance");
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
