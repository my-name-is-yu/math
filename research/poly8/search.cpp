#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;

struct Basis {
    Word pivot[64]{};

    Word reduce(Word value) const {
        // Keep nonpivot coordinates and eliminate every pivot coordinate.
        Word remaining = value;
        while (remaining) {
            int i = std::bit_width(remaining) - 1;
            if (pivot[i]) value ^= pivot[i];
            remaining = value & ((Word{1} << i) - 1);
        }
        return value;
    }

    bool add(Word value) {
        while (value) {
            int i = std::bit_width(value) - 1;
            if (!pivot[i]) {
                pivot[i] = value;
                return true;
            }
            value ^= pivot[i];
        }
        return false;
    }
};

struct Product {
    unsigned left, right;
    Word matrix, coordinates = 0;
};

Word read_bits(const std::string& bits, int width) {
    if (int(bits.size()) != width || bits.find_first_not_of("01") != std::string::npos)
        throw std::runtime_error("invalid binary vector");
    Word value = 0;
    for (int i = 0; i < width; ++i)
        value |= Word(bits[i] == '1') << i;
    return value;
}

std::string write_bits(Word value, int width) {
    std::string bits;
    for (int i = 0; i < width; ++i)
        bits += (value >> i & 1) ? '1' : '0';
    return bits;
}

Word outer(unsigned left, unsigned right, int n) {
    Word result = 0;
    for (int i = 0; i < n; ++i)
        if (left >> i & 1) result |= Word(right) << (i * n);
    return result;
}

// The coordinate vectors track the original generators through elimination.
struct Coordinates {
    Word pivot[64]{}, coefficient[64]{};

    Word reduce(Word matrix, Word& used) const {
        Word remaining = matrix;
        while (remaining) {
            int i = std::bit_width(remaining) - 1;
            if (pivot[i]) {
                matrix ^= pivot[i];
                used ^= coefficient[i];
            }
            remaining = matrix & ((Word{1} << i) - 1);
        }
        return matrix;
    }

    bool add(Word matrix, int index) {
        Word used = Word{1} << index;
        matrix = reduce(matrix, used);
        if (!matrix) return false;
        int i = std::bit_width(matrix) - 1;
        pivot[i] = matrix;
        coefficient[i] = used;
        return true;
    }
};

struct Seed {
    int n, count;
    std::vector<Product> products;
    std::vector<Word> hankel, output_coordinates;
    Coordinates basis;

    explicit Seed(const char* path) {
        std::ifstream input(path);
        if (!(input >> n >> count) || n < 1 || n > 8 || count < 1 || count >= 64)
            throw std::runtime_error("invalid seed header");
        hankel.resize(2 * n - 1);
        output_coordinates.resize(2 * n - 1);
        std::vector<Word> reconstructed(2 * n - 1);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                hankel[i+j] |= Word{1} << (i*n+j);
        for (int t = 0; t < count; ++t) {
            std::string l, r, o;
            if (!(input >> l >> r >> o)) throw std::runtime_error("missing seed term");
            const auto left = unsigned(read_bits(l, n)), right = unsigned(read_bits(r, n));
            const Word matrix = outer(left, right, n);
            if (!basis.add(matrix, t)) throw std::runtime_error("dependent seed products");
            products.push_back({left, right, matrix, Word{1} << t});
            Word output = read_bits(o, 2*n-1);
            for (int i = 0; i < 2*n-1; ++i)
                if (output >> i & 1) reconstructed[i] ^= matrix;
        }
        std::string extra;
        if (input >> extra || reconstructed != hankel)
            throw std::runtime_error("seed does not reconstruct convolution");
        for (int i = 0; i < 2*n-1; ++i)
            basis.reduce(hankel[i], output_coordinates[i]);
    }

    void write(const std::string& path, const std::vector<Product>& terms) const {
        Coordinates basis;
        for (unsigned i = 0; i < terms.size(); ++i)
            basis.add(terms[i].matrix, i);
        std::vector<Word> reconstruction(terms.size());
        for (int i = 0; i < 2*n-1; ++i) {
            Word from_terms = 0;
            if (basis.reduce(hankel[i], from_terms))
                throw std::runtime_error("candidate does not span output");
            for (unsigned t = 0; t < terms.size(); ++t)
                reconstruction[t] |= (from_terms >> t & 1) << i;
        }
        std::ofstream out(path);
        out << n << ' ' << terms.size() << '\n';
        for (unsigned i = 0; i < terms.size(); ++i)
            out << write_bits(terms[i].left, n) << ' ' << write_bits(terms[i].right, n)
                << ' ' << write_bits(reconstruction[i], 2*n-1) << '\n';
        if (!out) throw std::runtime_error("could not write candidate");
    }
};

std::map<Word, std::vector<Product>> rank_one_cosets(const Seed& seed, bool symmetric) {
    std::map<Word, std::vector<Product>> cosets;
    for (unsigned l = 1; l < (1u << seed.n); ++l) {
        const unsigned first = symmetric ? l : 1, end = symmetric ? l+1 : (1u << seed.n);
        for (unsigned r = first; r < end; ++r) {
            Product p{l, r, outer(l, r, seed.n)};
            Word residue = seed.basis.reduce(p.matrix, p.coordinates);
            cosets[residue].push_back(p);
        }
    }
    return cosets;
}

struct Pool {
    std::vector<Product> inside;
    std::vector<std::vector<Product>> outside;

    Pool(const Seed& seed, bool symmetric) {
        auto cosets = rank_one_cosets(seed, symmetric);
        inside = std::move(cosets[0]);
        for (auto& [residue, points] : cosets)
            if (residue && points.size() > 1) outside.push_back(std::move(points));
    }
};

void count_triangles(const Seed& seed, bool symmetric) {
    const auto cosets = rank_one_cosets(seed, symmetric);
    std::vector<Word> keys;
    for (const auto& [key, points] : cosets)
        if (key) keys.push_back(key);
    const std::unordered_set<Word> present(keys.begin(), keys.end());
    Word triangles = 0;
    for (std::size_t i = 0; i < keys.size(); ++i) {
        for (std::size_t j = i+1; j < keys.size(); ++j) {
            Word third = keys[i] ^ keys[j];
            if (third > keys[j] && present.contains(third)) ++triangles;
        }
    }
    std::cout << "classes=" << keys.size() << " triangles=" << triangles << '\n';
}

struct Counts {
    Word total = 0, dimension = 0, zero = 0, one = 0, higher = 0;
};

struct Search {
    const Seed& seed;
    const Pool& pool;
    const std::string& output;
    Counts counts;

    bool save(Word removed, std::vector<Product> added) const {
        for (int t = 0; t < seed.count; ++t)
            if (!(removed >> t & 1)) added.push_back(seed.products[t]);
        if (int(added.size()) >= seed.count) throw std::logic_error("candidate exceeds budget");
        seed.write(output, added);
        std::cout << "FOUND removed=" << removed << " products=" << added.size() << '\n';
        return true;
    }

    bool check_classes(std::vector<std::pair<Word, const Product*>>& classes, int deficit,
                       int d, Word removed, const Basis& inside_span,
                       const std::vector<Product>& inside_terms) const {
        if (int(classes.size()) <= deficit) return false;
        std::stable_sort(classes.begin(), classes.end(),
                         [](const auto& a, const auto& b) { return a.first < b.first; });
        for (auto first = classes.begin(); first != classes.end();) {
            auto end = first+1;
            while (end != classes.end() && end->first == first->first) ++end;
            if (end-first > deficit) {
                Basis span = inside_span;
                auto added = inside_terms;
                const Product& anchor = *first->second;
                added.push_back(anchor);
                for (auto it = first+1; it != end; ++it) {
                    const Product& p = *it->second;
                    if (span.add((p.coordinates ^ anchor.coordinates) & removed)) {
                        added.push_back(p);
                        if (int(added.size()) == d+1) return save(removed, added);
                    }
                }
            }
            first = end;
        }
        return false;
    }

    bool check(Word removed, int k) {
        ++counts.total;
        Basis need;
        int d = 0;
        for (Word h : seed.output_coordinates) d += need.add(h & removed);
        const int slack = k-1-d;
        if (slack < 0) {
            ++counts.dimension;
            return false;
        }
        if (slack == 0) ++counts.zero;
        if (slack == 1) ++counts.one;
        if (slack > 1) ++counts.higher;
        Basis inside_span;
        std::vector<Product> inside_terms;
        for (const Product& p : pool.inside) {
            Word image = p.coordinates & removed;
            if (!need.reduce(image) && inside_span.add(image)) inside_terms.push_back(p);
        }
        const int deficit = d - int(inside_terms.size());
        if (deficit == 0) return save(removed, inside_terms);
        if (slack == 0) return false;
        // Each W-coset refines into cosets modulo U=S+H, by reducing coordinates
        // after projecting away kept seed coordinates.
        std::vector<std::pair<Word, const Product*>> classes;
        for (const auto& group : pool.outside) {
            if (int(group.size()) <= deficit) continue;
            classes.clear();
            for (const Product& p : group)
                classes.emplace_back(need.reduce(p.coordinates & removed), &p);
            if (check_classes(classes, deficit, d, removed, inside_span, inside_terms)) return true;
        }
        // Nonzero U-cosets of points in W also have to be tested.
        classes.clear();
        for (const Product& p : pool.inside) {
            Word residue = need.reduce(p.coordinates & removed);
            if (residue) classes.emplace_back(residue, &p);
        }
        return check_classes(classes, deficit, d, removed, inside_span, inside_terms);
    }
};

bool contains_output(const Seed& seed, const Basis& span) {
    for (Word h : seed.output_coordinates)
        if (span.reduce(h)) return false;
    return true;
}

// Enumerate the orthogonal space H^perp in seed coordinates.
std::vector<Word> annihilator(const Seed& seed) {
    Basis equations;
    for (Word h : seed.output_coordinates) equations.add(h);
    std::vector<Word> dual{0};
    for (int i = 0; i < seed.count; ++i) {
        if (equations.pivot[i]) continue;
        Word w = Word{1} << i;
        for (int j = i+1; j < seed.count; ++j)
            if (std::popcount(w & equations.pivot[j]) % 2) w |= Word{1} << j;
        for (std::size_t k = 0, old_size = dual.size(); k < old_size; ++k)
            dual.push_back(dual[k] ^ w);
    }
    return dual;
}

// Check all rank-(r-1) spans in W and in each one-dimensional extension of W.
bool check_extensions(const Seed& seed, const Pool& pool, const std::string& output) {
    if (pool.inside.size() > 64)
        throw std::runtime_error("extension mode supports at most 64 rank-one matrices in W");
    const int target = seed.count - 1;
    const auto dual = annihilator(seed);
    auto keep = [&](Word mask, Basis& span) {
        std::vector<Product> terms;
        for (; mask; mask &= mask-1) {
            const Product& p = pool.inside[std::countr_zero(mask)];
            if (span.add(p.coordinates)) terms.push_back(p);
        }
        return terms;
    };
    std::vector<Word> zeros;
    for (Word w : dual) {
        Word mask = 0;
        for (std::size_t i = 0; i < pool.inside.size(); ++i)
            if (!(std::popcount(w & pool.inside[i].coordinates) % 2)) mask |= Word{1} << i;
        zeros.push_back(mask);
        if (w && std::popcount(mask) >= target) {
            Basis span;
            auto terms = keep(mask, span);
            if (contains_output(seed, span)) {
                seed.write(output, terms);
                std::cout << "FOUND in W products=" << terms.size() << '\n';
                return true;
            }
        }
    }
    int max_group = 0;
    for (const auto& group : pool.outside) max_group = std::max(max_group, int(group.size()));
    Word planes = 0, eligible = 0, tested_classes = 0;
    for (std::size_t i = 1; i < dual.size(); ++i) {
        for (std::size_t j = i+1; j < dual.size(); ++j) {
            if ((i ^ j) <= j) continue;  // One pair per two-dimensional subspace.
            ++planes;
            const Word mask = zeros[i] & zeros[j];
            if (std::popcount(mask) + max_group < target) continue;
            Basis span;
            const auto terms = keep(mask, span);
            const int needed = target - int(terms.size());
            if (needed > max_group) continue;
            ++eligible;
            for (const auto& group : pool.outside) {
                if (int(group.size()) < needed) continue;
                std::array<std::vector<const Product*>, 4> classes;
                for (const Product& p : group) {
                    int signature = (std::popcount(p.coordinates & dual[i]) % 2) * 2
                                  + std::popcount(p.coordinates & dual[j]) % 2;
                    classes[signature].push_back(&p);
                }
                for (const auto& points : classes) {
                    if (int(points.size()) < needed) continue;
                    ++tested_classes;
                    Basis augmented = span;
                    auto combined = terms;
                    const Product& anchor = *points.front();
                    combined.push_back(anchor);
                    for (std::size_t k = 1; k < points.size(); ++k)
                        if (augmented.add(points[k]->coordinates ^ anchor.coordinates))
                            combined.push_back(*points[k]);
                    if (contains_output(seed, augmented)) {
                        if (int(combined.size()) > target)
                            throw std::logic_error("extension candidate exceeds budget");
                        seed.write(output, combined);
                        std::cout << "FOUND in W+line products=" << combined.size() << '\n';
                        return true;
                    }
                }
            }
        }
    }
    std::cout << "extensions=complete hyperplanes=" << dual.size()-1 << " planes=" << planes
              << " eligible_planes=" << eligible << " tested_classes=" << tested_classes << '\n';
    return false;
}

int main(int argc, char** argv) try {
    if (argc != 7 && argc != 5 && argc != 4) {
        std::cerr << "usage: search SEED symmetric|independent MIN_K MAX_K LIMIT_PER_K OUTPUT\n"
                  << "       search SEED symmetric|independent extensions OUTPUT\n"
                  << "       search SEED symmetric|independent triangles\n"
                  << "LIMIT_PER_K=0 exhausts the range; otherwise visit the first masks in numeric order\n";
        return 2;
    }
    const Seed seed(argv[1]);
    const std::string mode = argv[2];
    if (mode != "symmetric" && mode != "independent")
        throw std::runtime_error("invalid mode");
    if (mode == "symmetric")
        for (const Product& p : seed.products)
            if (p.left != p.right) throw std::runtime_error("symmetric mode needs a symmetric seed");
    if (argc == 4) {
        if (std::string(argv[3]) != "triangles") throw std::runtime_error("invalid command");
        count_triangles(seed, mode == "symmetric");
        return 0;
    }
    const Pool pool(seed, mode == "symmetric");
    std::size_t largest = 0;
    for (const auto& group : pool.outside) largest = std::max(largest, group.size());
    std::cout << "mode=" << mode << " inside_W=" << pool.inside.size()
              << " nonsingleton_outside_W=" << pool.outside.size()
              << " largest_outside_W=" << largest << std::endl;
    if (argc == 5) {
        if (std::string(argv[3]) != "extensions") throw std::runtime_error("invalid command");
        check_extensions(seed, pool, argv[4]);
        return 0;
    }
    const int low = std::stoi(argv[3]), high = std::stoi(argv[4]);
    const Word limit = std::stoull(argv[5]);
    const std::string output = argv[6];
    if (low < 1 || high < low || high > seed.count) throw std::runtime_error("invalid k range");
    for (int k = low; k <= high; ++k) {
        Search search{seed, pool, output, {}};
        const Word end = Word{1} << seed.count;
        Word removed = (Word{1} << k)-1;
        for (; removed < end && (!limit || search.counts.total < limit);) {
            if (search.check(removed, k)) return 0;
            Word lowest = removed & -removed;
            Word ripple = removed + lowest;
            removed = ripple | (((removed ^ ripple) >> 2) >> std::countr_zero(lowest));
        }
        const auto& [total, dimension, zero, one, higher] = search.counts;
        std::cout << "k=" << k << " visited=" << total << " dimension_reject=" << dimension
                  << " slack0=" << zero << " slack1=" << one << " slack2plus_partial=" << higher
                  << " masks=" << (removed >= end ? "complete" : "prefix") << std::endl;
    }
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
