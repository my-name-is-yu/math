#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

struct Circuit {
    std::vector<std::pair<int, int>> gates;
    std::vector<int> outputs;
};

Circuit greedy(int n, const std::vector<unsigned>& targets, std::mt19937& random, int jitter) {
    std::vector<unsigned> values;
    std::vector<int> indices(1u << n, -1);
    for (int i = 0; i < n; ++i) {
        values.push_back(1u << i);
        indices[1u << i] = i;
    }
    std::vector<std::uint8_t> distance(1u << n), updated(distance.size());
    for (unsigned mask = 0; mask < distance.size(); ++mask) distance[mask] = std::popcount(mask);
    std::vector<char> seen(distance.size());
    std::vector<unsigned> active = targets;
    Circuit circuit;
    while (true) {
        std::erase_if(active, [&](unsigned value) { return indices[value] != -1; });
        if (active.empty()) break;
        std::fill(seen.begin(), seen.end(), 0);
        int best_score = -1, best_a = -1, best_b = -1;
        int tied = 0;
        for (int a = 0; a < int(values.size()); ++a) {
            for (int b = 0; b < a; ++b) {
                const unsigned value = values[a] ^ values[b];
                if (indices[value] != -1 || seen[value]) continue;
                seen[value] = 1;
                int improvements = 0;
                for (unsigned target : active) {
                    if (distance[target ^ value] + 1 < distance[target]) {
                        ++improvements;
                    }
                }
                if (!improvements) continue;
                int score = 4*improvements + (jitter ? random() % jitter : 0);
                if (score > best_score || (score == best_score && random() % ++tied == 0)) {
                    best_a = a;
                    best_b = b;
                    if (score > best_score) tied = 1;
                    best_score = score;
                }
            }
        }
        if (best_a < 0) throw std::logic_error("no distance-reducing addition found");
        const unsigned value = values[best_a] ^ values[best_b];
        indices[value] = values.size();
        values.push_back(value);
        circuit.gates.emplace_back(best_a, best_b);
        for (unsigned mask = 0; mask < distance.size(); ++mask)
            updated[mask] = std::min<int>(distance[mask], 1 + distance[mask ^ value]);
        distance.swap(updated);
    }
    for (unsigned target : targets) circuit.outputs.push_back(indices[target]);
    return circuit;
}

void write(std::ostream& out, int n, const Circuit& circuit) {
    out << n << ' ' << circuit.gates.size() << ' ' << circuit.outputs.size() << '\n';
    for (auto [a, b] : circuit.gates) out << a << ' ' << b << '\n';
    for (int index : circuit.outputs) out << index << '\n';
}

int main(int argc, char** argv) try {
    if (argc != 5) throw std::invalid_argument("usage: linear_search TARGETS TRIALS RNG OUTPUT");
    std::ifstream input(argv[1]);
    const int trials = std::stoi(argv[2]);
    std::mt19937 random(std::stoul(argv[3]));
    int n, count;
    if (!(input >> n >> count) || n < 1 || n > 16 || count < 1 || trials < 1)
        throw std::runtime_error("invalid targets or trial count");
    std::vector<unsigned> targets(count);
    for (unsigned& target : targets)
        if (!(input >> target) || !target || target >= (1u << n))
            throw std::runtime_error("invalid target mask");
    int best = -1;
    for (int trial = 0; trial < trials; ++trial) {
        const int jitter = std::array{0, 3, 6, 12}[trial % 4];
        Circuit candidate = greedy(n, targets, random, jitter);
        if (int cost = candidate.gates.size(); best < 0 || cost < best) {
            best = cost;
            std::ofstream output(argv[4]);
            write(output, n, candidate);
            if (!output) throw std::runtime_error("could not write circuit");
            std::cout << "trial=" << trial << " gates=" << best << std::endl;
        }
    }
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
