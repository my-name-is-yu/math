// Fixed-pair Hamiltonian cycle sieve, adapted from ../invent/wave10_basis16.cpp.
// All matrices use A[i][j] for an arc i -> j. Field addition is XOR.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int MaxN = 24;
using F = uint8_t;
using Row = std::array<F, MaxN>;
using Matrix = std::array<Row, MaxN>;

void require(bool test, const char* reason) {
    if (!test) throw std::runtime_error(reason);
}

struct Field {
    unsigned size = 1, modulus = 0;
    std::array<std::array<F, 256>, 256> product{};
    std::array<F, 256> reciprocal{};

    explicit Field(unsigned n) {
        while (size < 4 * n) size *= 2;
        require(size <= 256, "field exceeds lookup table");
        for (unsigned candidate = size + 1; candidate < 2 * size; candidate += 2) {
            unsigned generator = 1;
            std::array<bool, 256> seen{};
            while (generator && !seen[generator]) {
                seen[generator] = true;
                generator <<= 1;
                if (generator & size) generator ^= candidate;
            }
            if (generator == 1 &&
                std::count(seen.begin(), seen.end(), true) == size - 1) {
                modulus = candidate;
                break;
            }
        }
        require(modulus != 0, "no primitive modulus found");
        for (unsigned a = 0; a < size; ++a) {
            for (unsigned b = 0; b < size; ++b) {
                F v = raw_mul(a, b);
                product[a][b] = v;
                if (v == 1) reciprocal[a] = F(b);
            }
            require(!a || reciprocal[a], "nonzero element lacks inverse");
        }
    }

    F raw_mul(unsigned a, unsigned b) const {
        unsigned answer = 0;
        while (b) {
            if (b & 1) answer ^= a;
            a <<= 1;
            if (a & size) a ^= modulus;
            b >>= 1;
        }
        return F(answer);
    }
};

// Gauss--Jordan only for the dual basis. Return zero when singular.
F invert(const Field& field, Matrix a, Matrix& inverse, int n) {
    inverse = {};
    for (int i = 0; i < n; ++i) inverse[i][i] = 1;
    F d = 1;
    for (int j = 0; j < n; ++j) {
        int p = j;
        while (p < n && !a[p][j]) ++p;
        if (p == n) return 0;
        std::swap(a[p], a[j]);
        std::swap(inverse[p], inverse[j]);
        d = field.product[d][a[j][j]];
        const auto& scale = field.product[field.reciprocal[a[j][j]]];
        for (int k = j; k < n; ++k) a[j][k] = scale[a[j][k]];
        for (int k = 0; k < n; ++k) inverse[j][k] = scale[inverse[j][k]];
        for (int i = 0; i < n; ++i) {
            if (i == j || !a[i][j]) continue;
            const auto& factor = field.product[a[i][j]];
            for (int k = j; k < n; ++k) a[i][k] ^= factor[a[j][k]];
            for (int k = 0; k < n; ++k) inverse[i][k] ^= factor[inverse[j][k]];
        }
    }
    return d;
}

struct Stats {
    uint64_t points = 0, determinants = 0;
    unsigned good = 0, tested = 0, singular = 0;
};

// When x[j] = 0, cofactor column j has only its diagonal. Peel these
// columns at once. The surviving minor is built in a reused stack buffer.
F cofactor_term(const Field& field, const Matrix& a, const Row& x, const Row& ax,
                int root, Matrix& work, Stats& stats) {
    F d = ax[root];
    if (!d) return 0;
    std::array<int, MaxN> kept;
    int k = 0;
    for (int i = 0; i < root; ++i) {
        if (x[i]) kept[k++] = i;
        else if (!ax[i]) return 0;
        else d = field.product[d][ax[i]];
    }
    ++stats.determinants;
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j)
            work[i][j] = field.product[x[kept[j]]][a[kept[i]][kept[j]]];
        work[i][i] ^= ax[kept[i]];
    }
    for (int j = 0; j < k; ++j) {
        int p = j;
        while (p < k && !work[p][j]) ++p;
        if (p == k) return 0;
        std::swap(work[p], work[j]);
        const F pivot = work[j][j];
        d = field.product[d][pivot];
        for (int i = j + 1; i < k; ++i) {
            if (!work[i][j]) continue;
            const auto& add = field.product[field.product[work[i][j]][field.reciprocal[pivot]]];
            for (int h = j + 1; h < k; ++h) work[i][h] ^= add[work[j][h]];
        }
    }
    return d;
}

struct Point {
    Row x{}, ax{};
    void add(const Point& other, int n) {
        for (int i = 0; i < n; ++i) {
            x[i] ^= other.x[i];
            ax[i] ^= other.ax[i];
        }
    }
};

// Digit values enumerate 10, 01, 11 for each pair, and 0, 1 for
// the unpaired vertex when n is odd. Maintain x and A*x incrementally.
F restricted_sum(const Field& field, const Matrix& a, const Matrix& p, int n, Stats& stats) {
    std::array<std::array<Point, 3>, MaxN> changes{};
    const int pairs = n / 2, digits = pairs + n % 2;
    Point point;
    for (int j = 0; j < n; ++j) {
        Point column;
        for (int i = 0; i < n; ++i) column.x[i] = p[i][j];
        for (int i = 0; i < n; ++i)
            for (int h = 0; h < n; ++h)
                column.ax[i] ^= field.product[a[i][h]][column.x[h]];
        const int digit = j / 2;
        if (digit == pairs) changes[digit][0] = column;
        else {
            changes[digit][(j % 2) ? 2 : 1] = column;
            changes[digit][0].add(column, n);
            if (!(j % 2)) point.add(column, n);
        }
    }
    std::array<int, MaxN> word{};
    Matrix work{};
    F total = 0;
    while (true) {
        total ^= cofactor_term(field, a, point.x, point.ax, n - 1, work, stats);
        ++stats.points;
        int j = 0;
        for (; j < digits; ++j) {
            point.add(changes[j][word[j]], n);
            if (++word[j] < (j < pairs ? 3 : 2)) break;
            word[j] = 0;
        }
        if (j == digits) return total;
    }
}

struct Reference {
    uint64_t tours = 0;
    F value = 0;
};

void visit(const Field& field, const Matrix& a, const std::array<unsigned, MaxN>& adj,
           int root, int head, unsigned available, F weight, Reference& ref) {
    if (!available) {
        if (a[head][root]) {
            ++ref.tours;
            ref.value ^= field.raw_mul(weight, a[head][root]);
        }
        return;
    }
    for (unsigned opts = adj[head] & available; opts; opts &= opts - 1) {
        int j = std::countr_zero(opts);
        visit(field, a, adj, root, j, available ^ (1u << j),
              field.raw_mul(weight, a[head][j]), ref);
    }
}

Reference direct(const Field& field, const Matrix& a, int n) {
    std::array<unsigned, MaxN> adj{};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (a[i][j]) adj[i] |= 1u << j;
    Reference ref;
    visit(field, a, adj, n - 1, n - 1, (1u << (n - 1)) - 1, 1, ref);
    return ref;
}

F subset_dp(const Field& field, const Matrix& a, int n) {
    const int root = n - 1;
    const unsigned end = (1u << n) - 1;
    std::vector<F> dp((end + 1) * n);
    dp[(1u << root) * n + root] = 1;
    for (unsigned s = 1u << root; s <= end; ++s) {
        for (int i = 0; i < n; ++i) {
            const F v = dp[s * n + i];
            if (!v) continue;
            for (unsigned opts = end ^ s; opts; opts &= opts - 1) {
                int j = std::countr_zero(opts);
                dp[(s | (1u << j)) * n + j] ^= field.product[v][a[i][j]];
            }
        }
    }
    F result = 0;
    for (int i = 0; i < root; ++i) result ^= field.product[dp[end * n + i]][a[i][root]];
    return result;
}

F recover(const Field& field, const Matrix& a, int n, Stats& stats, bool audit_samples = false) {
    const int pairs = n / 2;
    require(field.size >= unsigned(2 * pairs + 1), "field too small for padding");
    Row nodes{}, values{};
    for (int t = 0; t <= 2 * pairs; ++t) {
        Matrix padded = a, dual{}, inverse;
        for (int i = 0; i < pairs; ++i) {
            padded[i][pairs + i] ^= F(t);
            dual[2 * i][i] = 1;
            dual[2 * i + 1] = padded[i];
        }
        if (n % 2) dual[n - 1][n - 1] = 1;
        ++stats.tested;
        const F d = invert(field, dual, inverse, n);
        if (!d) {
            ++stats.singular;
            continue;
        }
        const F value = field.product[d][restricted_sum(field, padded, inverse, n, stats)];
        if (audit_samples) require(value == direct(field, padded, n).value, "padded sample mismatch");
        const unsigned good = stats.good++;
        if (!t) return value;
        nodes[good] = F(t);
        values[good] = value;
        if (stats.good == unsigned(pairs + 1)) {
            F result = 0;
            for (int i = 0; i <= pairs; ++i) {
                F value_at_zero = values[i];
                for (int j = 0; j <= pairs; ++j)
                    if (i != j) {
                        value_at_zero = field.product[value_at_zero][nodes[j]];
                        value_at_zero = field.product[value_at_zero][field.reciprocal[nodes[i] ^ nodes[j]]];
                    }
                result ^= value_at_zero;
            }
            return result;
        }
    }
    throw std::runtime_error("insufficient nonsingular samples");
}

void validate_stats(int n, const Stats& stats) {
    uint64_t expected = 1u << (n % 2);
    for (int i = 0; i < n / 2; ++i) expected *= 3;
    require(stats.points == expected * stats.good, "mixed-radix visit count mismatch");
    require(stats.tested == stats.good + stats.singular, "padding count mismatch");
    require(stats.determinants <= stats.points, "invalid determinant count");
    require(stats.good == 1 || stats.good == unsigned(n / 2 + 1), "invalid interpolation size");
}

template <typename Draw>
Matrix set_weights(const Field& field, const Matrix& support, int n, Draw& rng) {
    Matrix a{};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (support[i][j]) a[i][j] = F(rng() & (field.size - 1));
    return a;
}

struct Graph {
    Matrix support{};
    std::vector<int> witness;
};

Graph make_graph(int n, const std::string& name, std::mt19937& rng) {
    Graph graph;
    if (name == "split_no") {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                graph.support[i][j] = i != j && ((i < n / 2) == (j < n / 2));
        return graph;
    }
    for (int i = 0; i < n; ++i) graph.witness.push_back(i);
    std::shuffle(graph.witness.begin(), graph.witness.end(), rng);
    for (int i = 0; i < n; ++i)
        graph.support[graph.witness[i]][graph.witness[(i + 1) % n]] = 1;
    if (name == "dense_yes") {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j && rng() % 10 < 7) graph.support[i][j] = 1;
    } else if (name == "sparse_yes") {
        int extras = 0;
        while (extras < n) {
            const int i = rng() % n, j = rng() % n;
            if (i == j || graph.support[i][j]) continue;
            graph.support[i][j] = 1;
            ++extras;
        }
    } else require(name == "unique_yes", "unknown instance family");
    return graph;
}

// The two leaves can only enter the same center. The bidirected star
// keeps the support strongly connected at either tested density.
Graph random_obstruction(int n, bool dense, std::mt19937& rng) {
    Graph g;
    std::vector<int> v(n);
    for (int i = 0; i < n; ++i) v[i] = i;
    std::shuffle(v.begin(), v.end(), rng);
    for (int i = 1; i < n; ++i) {
        g.support[v[i]][v[0]] = 1;
        g.support[v[0]][v[i]] = 1;
    }
    std::vector<std::pair<int, int>> candidates;
    for (int i = 3; i < n; ++i)
        for (int j = 1; j < n; ++j)
            if (i != j) candidates.emplace_back(v[i], v[j]);
    std::shuffle(candidates.begin(), candidates.end(), rng);
    for (size_t k = 0; k < candidates.size(); ++k) {
        const auto [i, j] = candidates[k];
        if (dense ? rng() % 10 < 7 : k < unsigned(n))
            g.support[i][j] = 1;
    }
    return g;
}

void trial_stream() {
    constexpr unsigned trials = 128;
    std::cout << "n,case,graph_seed,weight_seed_base,field_size,arcs,truth,"
                 "trials,zero_values,singular_at_zero,unique_theory\n";
    for (int n : {6, 8}) {
        const Field field(n);
        const auto names = {"dense_yes", "sparse_yes", "unique_yes", "split_no",
                            "sparse_no", "dense_no"};
        unsigned family = 0;
        for (const std::string name : names) {
            const uint32_t graph_seed = 0x51830000u ^ (unsigned(n) << 8) ^ family;
            const uint32_t weight_seed_base = 0x9AD20000u ^ (unsigned(n) << 10) ^ (family << 7);
            std::mt19937 graph_rng(graph_seed);
            Matrix support{};
            if (name == "sparse_no") {
                // The last vertex is isolated; the rest form a directed cycle.
                for (int i = 0; i < n - 1; ++i) support[i][(i + 1) % (n - 1)] = 1;
            } else if (name == "dense_no") {
                // Allow forward, but no backward, arcs between the two blocks.
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (i != j && !(i >= n / 2 && j < n / 2))
                            support[i][j] = graph_rng() % 10 < 9;
            } else support = make_graph(n, name, graph_rng).support;
            const bool truth = name.ends_with("_yes");
            const Reference ref = direct(field, support, n);
            require(bool(ref.tours) == truth, "stream support truth mismatch");
            if (name == "unique_yes") require(ref.tours == 1, "nonunique stream fixture");
            unsigned zeros = 0, singular = 0;
            for (unsigned rep = 0; rep < trials; ++rep) {
                std::mt19937 weight_rng(weight_seed_base ^ rep);
                const Matrix a = set_weights(field, support, n, weight_rng);
                Stats stats;
                const F value = recover(field, a, n, stats);
                validate_stats(n, stats);
                require(direct(field, a, n).value == value, "stream weighted oracle mismatch");
                zeros += value == 0;
                singular += stats.singular != 0;
            }
            int arcs = 0;
            for (const auto& row : support) arcs += std::count(row.begin(), row.end(), F(1));
            double theory = 1;
            for (int i = 0; i < n; ++i) theory *= 1 - 1.0 / field.size;
            std::cout << n << ',' << name << ',' << graph_seed << ',' << weight_seed_base << ','
                      << field.size << ',' << arcs << ',' << truth << ',' << trials << ','
                      << zeros << ',' << singular << ',';
            if (name == "unique_yes") std::cout << std::fixed << std::setprecision(8) << 1 - theory;
            std::cout << std::endl;
            ++family;
        }
    }
}

void exhaustive_validation() {
    uint64_t cases = 0, singular = 0, samples = 0, singular_yes = 0;
    for (int n : {2, 3, 4}) {
        const Field field(n);
        std::vector<std::pair<int, int>> arcs;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j) arcs.emplace_back(i, j);
        for (unsigned mask = 0; mask < (1u << arcs.size()); ++mask) {
            Matrix support{};
            for (unsigned k = 0; k < arcs.size(); ++k)
                if (mask & (1u << k)) support[arcs[k].first][arcs[k].second] = 1;
            std::mt19937 rng(0x48A50000u ^ (unsigned(n) << 16) ^ mask);
            for (const Matrix& a : {support, set_weights(field, support, n, rng)}) {
                Stats stats;
                const F result = recover(field, a, n, stats, true);
                require(result == direct(field, a, n).value, "exhaustive recovery mismatch");
                validate_stats(n, stats);
                ++cases;
                samples += stats.good;
                if (stats.singular) {
                    ++singular;
                    if (result) ++singular_yes;
                }
            }
        }
    }
    std::cout << "exhaustive_weighted_matrices=" << cases
              << " direct_padded_sample_checks=" << samples
              << " singular_at_zero=" << singular
              << " singular_at_zero_nonzero_recovery=" << singular_yes << '\n';
}

void measure(int max_n, int repetitions, bool obstruction = false) {
    std::cout << "n,case,rep,graph_seed,weight_seed,field_size,field_modulus,arcs,truth,value,"
                 "good_samples,singular_samples,tested_samples,sieve_points,determinants,oracle,oracle_value,ms\n";
    for (int n : {6, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24}) {
        if (n > max_n) break;
        const std::vector<std::string> names = obstruction
            ? std::vector<std::string>{"dense_bottleneck_no", "sparse_bottleneck_no"}
            : std::vector<std::string>{"dense_yes", "sparse_yes", "split_no", "unique_yes"};
        unsigned family = 0;
        for (const std::string& name : names) {
            const uint32_t graph_seed = 0x51830000u ^ (unsigned(n) << 8) ^ family;
            std::mt19937 graph_rng(graph_seed);
            // This timer includes the field setup, graph generation, and weighting.
            // Oracle checks and output are outside it.
            for (int rep = 0; rep < repetitions; ++rep) {
                const uint32_t weight_seed = 0xC19E0000u ^ (unsigned(n) << 10) ^
                                             (family << 7) ^ unsigned(rep);
                const uint32_t used_graph_seed = graph_seed + (obstruction ? unsigned(rep) : 0u);
                graph_rng.seed(used_graph_seed);
                std::mt19937 weight_rng(weight_seed);
                const auto start = std::chrono::steady_clock::now();
                const Field field(n);
                const Graph graph = obstruction ? random_obstruction(n, name == "dense_bottleneck_no", graph_rng)
                                                : make_graph(n, name, graph_rng);
                const Matrix a = set_weights(field, graph.support, n, weight_rng);
                Stats stats;
                const F value = recover(field, a, n, stats);
                const double ms = std::chrono::duration<double, std::milli>(
                    std::chrono::steady_clock::now() - start).count();
                validate_stats(n, stats);
                int arcs = 0;
                for (const auto& row : graph.support)
                    arcs += std::count(row.begin(), row.end(), F(1));
                const bool truth = !obstruction && name != "split_no";
                std::string oracle = "none";
                int oracle_value = -1;
                if (n <= 10) {
                    const Reference support = direct(field, graph.support, n);
                    require(bool(support.tours) == truth, "graph existence mismatch");
                    if (name == "unique_yes") require(support.tours == 1, "nonunique fixture");
                    oracle = "direct";
                    oracle_value = direct(field, a, n).value;
                } else if (n <= 16) {
                    oracle = "subset_dp";
                    oracle_value = subset_dp(field, a, n);
                } else if (!truth) {
                    oracle = obstruction ? "forced_head" : "split_invariant";
                    oracle_value = 0;
                } else if (name == "unique_yes") {
                    oracle = "cycle_product";
                    oracle_value = 1;
                    for (int j = 0; j < n; ++j)
                        oracle_value = field.raw_mul(
                            oracle_value, a[graph.witness[j]][graph.witness[(j + 1) % n]]);
                }
                if (!truth) require(!value, "false positive on disconnected graph");
                if (oracle_value >= 0) require(value == oracle_value, "weighted reference mismatch");
                std::cout << n << ',' << name << ',' << rep << ',' << used_graph_seed << ',' << weight_seed
                          << ',' << field.size << ',' << field.modulus << ',' << arcs << ',' << truth
                          << ',' << unsigned(value) << ',' << stats.good << ',' << stats.singular
                          << ',' << stats.tested << ',' << stats.points << ',' << stats.determinants
                          << ',' << oracle << ',' << oracle_value << ',' << std::fixed
                          << std::setprecision(6) << ms << std::endl;
            }
            ++family;
        }
    }
}

// Input: n, then n*n binary entries in row-major order. This path never
// allocates the exponential-space reference DP used in benchmark mode.
void decide() {
    int n;
    require(bool(std::cin >> n) && n >= 2 && n <= MaxN, "expected order 2..24");
    Matrix support{};
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int entry;
            require(bool(std::cin >> entry) && (entry == 0 || entry == 1),
                    "expected binary adjacency matrix");
            require(i != j || !entry, "expected loopless graph");
            support[i][j] = F(entry);
        }
    }
    const Field field(n);
    const int width = std::bit_width(field.size) - 1;
    std::ifstream entropy("/dev/urandom", std::ios::binary);
    require(entropy.is_open(), "cannot open OS random source");
    unsigned buffer = 0;
    int available = 0;
    auto draw = [&]() {
        while (available < width) {
            const int byte = entropy.get();
            require(byte != std::char_traits<char>::eof(), "OS random source unavailable");
            buffer |= unsigned(byte) << available;
            available += 8;
        }
        const unsigned weight = buffer & (field.size - 1);
        buffer >>= width;
        available -= width;
        return weight;
    };
    const Matrix a = set_weights(field, support, n, draw);
    Stats stats;
    std::cout << (recover(field, a, n, stats) ? "YES" : "NO") << '\n';
}

int main(int argc, char** argv) {
    try {
        require(argc >= 2, "usage: h0_benchmark validate | stream | measure [max_n] [repetitions]");
        const std::string mode = argv[1];
        if (mode == "decide") decide();
        else if (mode == "validate") exhaustive_validation();
        else if (mode == "stream") trial_stream();
        else if (mode == "measure" || mode == "obstruction") {
            const int max_n = argc > 2 ? std::stoi(argv[2]) : 20;
            const int repetitions = argc > 3 ? std::stoi(argv[3]) : 5;
            require(max_n >= 6 && max_n <= MaxN && repetitions >= 1 && repetitions <= 128,
                    "measurement requires 6 <= max_n <= 24 and 1 <= repetitions <= 128");
            measure(max_n, repetitions, mode == "obstruction");
        } else require(false, "unknown mode");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return EXIT_FAILURE;
    }
}
