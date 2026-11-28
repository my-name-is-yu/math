// Replay constructive six-product covers, testing every labeled slope before
// identifying shears. The input supplies six-variable blade bases. This does
// not enumerate circuits or assume that the supplied bases are exhaustive.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>

using Words = std::vector<unsigned>;
using Triple = std::array<unsigned, 3>;
constexpr unsigned slope_count = 1 << 18;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid slope-cover certificate");
}

unsigned read() {
    unsigned v;
    require(bool(std::cin >> v));
    return v;
}

Words sums(const Words& rows) {
    Words out{0};
    for (auto v : rows) {
        auto size = out.size();
        for (std::size_t i = 0; i < size; ++i) out.push_back(out[i] ^ v);
    }
    return out;
}

Words independent(const Words& rows) {
    std::array<unsigned, 18> pivots{};
    Words result;
    for (auto x : rows) {
        require(x < slope_count);
        while (x) {
            unsigned p = std::bit_width(x) - 1;
            if (!pivots[p]) {
                pivots[p] = x;
                result.push_back(x);
                break;
            }
            x ^= pivots[p];
        }
    }
    return result;
}

unsigned pack(unsigned col, unsigned linear) {
    unsigned packed = 0;
    for (int i = 0; i < 3; ++i)
        if ((col >> i) & 1) packed |= linear << (6*i);
    return packed;
}

unsigned wedge(unsigned a, unsigned b) {
    unsigned value = 0, k = 0;
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j, ++k) {
        auto bit = ((a >> i) & (b >> j)) ^ ((b >> i) & (a >> j));
        value |= (bit & 1) << k;
    }
    return value;
}

using Factors = std::array<std::pair<unsigned, unsigned>, 1 << 15>;

void cover_basis(const Triple& target, const Words& basis, const Factors& factors,
                 std::vector<bool>& covered) {
    require(basis.size() >= 3 && basis.size() <= 5 && independent(basis).size() == basis.size());
    auto values = sums(basis);
    Triple masks;
    for (int i = 0; i < 3; ++i) {
        auto it = std::find(values.begin(), values.end(), target[i]);
        require(it != values.end());
        masks[i] = it - values.begin();
    }
    Words toggles;
    for (unsigned j = 0; j < basis.size(); ++j) {
        auto [a,b] = factors.at(basis[j]);
        require(a && b);
        unsigned col = 0;
        for (int i = 0; i < 3; ++i) col |= ((masks[i] >> j) & 1) << i;
        toggles.push_back(pack(col, a));
        toggles.push_back(pack(col, b));
    }
    // The extra gates are z times arbitrary linear functions of the slice.
    // One choice of independent columns per allowed output subspace suffices.
    unsigned extra = 6 - basis.size();
    std::array<bool, 256> visited{};
    for (unsigned mask = 1; mask < 128; ++mask) {
        if (unsigned(std::popcount(mask)) != extra) continue;
        Words columns;
        for (unsigned i = 1; i < 8; ++i) if (mask & (1u << (i-1))) columns.push_back(i);
        if (independent(columns).size() != extra) continue;
        unsigned space = 0;
        for (auto v : sums(columns)) space |= 1u << v;
        if (visited[space]) continue;
        visited[space] = true;
        auto rows = toggles;
        for (auto c : columns)
            for (unsigned e = 1; e < 64; e <<= 1) rows.push_back(pack(c,e));
        for (auto slope : sums(independent(rows))) covered[slope] = true;
    }
}

Words shears(const Triple& target) {
    Words translations;
    for (unsigned e = 1; e < 64; e <<= 1) {
        unsigned slope = 0;
        for (int j = 0; j < 3; ++j) for (int i = 0; i < 6; ++i) {
            unsigned bit = std::popcount(target[j] & wedge(e, 1u << i)) & 1;
            slope |= bit << (6*j + i);
        }
        translations.push_back(slope);
    }
    return sums(independent(translations));
}

int main() {
    Factors factors{};
    for (unsigned a = 1; a < 64; ++a) for (unsigned b = a+1; b < 64; ++b)
        if (b < (a^b)) factors[wedge(a,b)] = {a,b};
    unsigned count = read();
    for (unsigned id = 0; id < count; ++id) {
        Triple target{read(),read(),read()};
        require(independent({target.begin(),target.end()}).size() == 3);
        std::vector<bool> covered(slope_count), visited(slope_count);
        unsigned bases = read();
        require(bases > 0);
        for (unsigned i = 0; i < bases; ++i) {
            Words basis(read());
            for (auto& v : basis) v = read();
            cover_basis(target, basis, factors, covered);
        }
        auto shifts = shears(target);
        unsigned classes = 0, holes = 0;
        for (unsigned s = 0; s < slope_count; ++s) if (!visited[s]) {
            ++classes;
            for (auto shift : shifts) {
                unsigned z = s ^ shift;
                require(!visited[z] && z >= s && covered[z] == covered[s]);
                visited[z] = true;
            }
            if (!covered[s]) {
                ++holes;
                std::cout << "H " << id << ' ' << s << '\n';
            }
        }
        require(classes * shifts.size() == slope_count);
        std::cout << "C " << id << ' ' << classes << ' ' << holes << '\n';
    }
    unsigned trailing;
    require(!(std::cin >> trailing) && std::cin.eof());
}
