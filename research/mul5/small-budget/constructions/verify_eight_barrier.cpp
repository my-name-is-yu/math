// g++ -O3 -std=c++20 verify_eight_barrier.cpp -o /tmp/eight-barrier
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Truth = std::array<std::uint64_t, 4>;
constexpr int inputs = 8;
constexpr int basis_size = inputs + 6 + 1;
constexpr int low_count = 1 << basis_size;
constexpr int prefix_limit = 1 << (inputs + 3);
constexpr int target_limit = 1 << (inputs + 6);
constexpr std::array<int, 6> target{1, 8192, 8325, 828809, 280478, 196679};

void require(bool condition) {
    if (!condition) throw std::runtime_error("failed eight-input barrier check");
}

Truth sum(Truth a, const Truth& b) {
    for (int i = 0; i < 4; ++i) a[i] ^= b[i];
    return a;
}

Truth multiply(Truth a, const Truth& b) {
    for (int i = 0; i < 4; ++i) a[i] &= b[i];
    return a;
}

void set(Truth& truth, int bit) {
    truth[bit / 64] |= std::uint64_t{1} << (bit % 64);
}

int highest(const Truth& truth) {
    for (int i = 3; i >= 0; --i)
        if (truth[i]) return 64 * i + 63 - std::countl_zero(truth[i]);
    return -1;
}

std::array<Truth, basis_size> make_basis() {
    std::array<Truth, basis_size> functions{};
    for (int x = 0; x < 256; ++x) {
        for (int i = 0; i < inputs; ++i)
            if ((x >> i) & 1) set(functions[i], x);
        int monomials = 0, k = 0;
        for (int i = 0; i < inputs; ++i)
            for (int j = i + 1; j < inputs; ++j, ++k)
                if ((x >> i) & (x >> j) & 1) monomials |= 1 << k;
        for (int i = 0; i < 6; ++i)
            if (std::popcount(static_cast<unsigned>(monomials & target[i])) % 2)
                set(functions[inputs + i], x);
        set(functions.back(), x);
    }
    return functions;
}

struct ByteProjection {
    int word;
    int shift;
    std::array<std::uint16_t, 256> table{};
};

// A residue has zero bits at a chosen set of pivot assignments.  Use a
// lossless table on just those 15 bits to subtract the subspace component.
struct Quotient {
    std::vector<ByteProjection> chunks;
    std::vector<Truth> corrections;

    Quotient(const std::array<Truth, basis_size>& functions, const std::vector<Truth>& low)
        : corrections(low_count) {
        std::array<Truth, 256> echelon{};
        for (Truth v : functions) {
            int p = highest(v);
            while (p >= 0 && highest(echelon[p]) >= 0) {
                v = sum(v, echelon[p]);
                p = highest(v);
            }
            require(p >= 0);
            echelon[p] = v;
        }
        int packed = 0;
        for (int offset = 0; offset < 256; offset += 8) {
            ByteProjection part{offset / 64, offset % 64};
            int count = packed;
            for (int i = 0; i < 8; ++i) {
                if (highest(echelon[offset + i]) < 0) continue;
                for (int byte = 0; byte < 256; ++byte)
                    part.table[byte] |= ((byte >> i) & 1) << packed;
                ++packed;
            }
            if (count != packed) chunks.push_back(part);
        }
        require(packed == basis_size);
        std::vector<bool> seen(low_count);
        for (const auto& v : low) {
            int key = index(v);
            require(!seen[key]);
            seen[key] = true;
            corrections[key] = v;
        }
    }

    int index(const Truth& v) const {
        int out = 0;
        for (const auto& c : chunks)
            out |= c.table[(v[c.word] >> c.shift) & 255];
        return out;
    }

    Truth residue(const Truth& v) const {
        return sum(v, corrections[index(v)]);
    }
};

struct Hash {
    std::size_t operator()(const Truth& truth) const {
        std::uint64_t result = 0;
        for (std::uint64_t z : truth) {
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            result = std::rotl(result ^ z ^ (z >> 31), 13);
        }
        return result;
    }
};

int main() {
    auto functions = make_basis();
    std::vector<Truth> low(low_count);
    for (unsigned i = 1; i < low_count; ++i)
        low[i] = sum(low[i & (i - 1)], functions[std::countr_zero(i)]);
    Quotient quotient(functions, low);
    std::unordered_set<Truth, Hash> prefix_classes;
    prefix_classes.reserve(700000);
    std::uint64_t prefix_planes = 0, total_planes = 0;
    // The three nonzero members of an operand plane have product unique
    // modulo the low wires: selecting either two changes it by a low wire.
    for (int b = 1; b < target_limit; ++b) {
        for (int a = 1; a < b; ++a) {
            if ((a ^ b) < b) continue;
            Truth residue = quotient.residue(multiply(low[a], low[b]));
            ++total_planes;
            if (b < prefix_limit) {
                ++prefix_planes;
                prefix_classes.insert(residue);
            } else {
                require(!prefix_classes.contains(residue));
            }
        }
    }
    require(prefix_planes == 698027 && prefix_classes.size() == 643072);
    require(total_planes == std::uint64_t(target_limit-1) * (target_limit-2) / 6);
    std::cout << prefix_planes << " prefix operand planes, " << prefix_classes.size()
              << " residues, " << total_planes << " total planes, zero external matches\n";
}
