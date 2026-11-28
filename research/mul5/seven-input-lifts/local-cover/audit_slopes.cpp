// Independent replay of the chart-cover count. A blade's entire polar image
// supplies its toggles, and extra products give a matrix of bounded rank.
// Check every labeled slope against the list of holes from the other checker.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int count = 1<<18;
void check(bool ok) { if (!ok) throw std::runtime_error("residual-rank audit failed"); }
int read_word(int bound) {
    int v;
    check(bool(std::cin >> v) && v >= 0 && v < bound);
    return v;
}
int contraction(int q, int x) {
    int y = 0, k = 0;
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j, ++k)
        if (q & (1<<k)) y ^= ((x>>j & 1)<<i) ^ ((x>>i & 1)<<j);
    return y;
}
struct Quotient {
    std::array<int,18> pivot{};
    int reduce(int x) const {
        for (int i = 17; i >= 0; --i) if (x & (1<<i)) x ^= pivot[i];
        return x;
    }
    void add(int x) {
        if (int r = reduce(x)) pivot[std::bit_width(unsigned(r))-1] = r;
    }
};
int matrix_rank(int s) {
    int x = s & 63, y = (s>>6) & 63, z = s>>12;
    return int(x != 0) + int(y != 0 && y != x) +
           int(z != 0 && z != x && z != y && z != (x^y));
}
} // namespace

int main() {
    std::array<std::vector<int>,4> residuals;
    for (int s = 0; s < count; ++s)
        for (int e = matrix_rank(s); e <= 3; ++e) residuals[e].push_back(s);
    int holes = 0;
    for (int chart = 0; chart < 136; ++chart) {
        std::array<int,3> target;
        for (auto& q : target) q = read_word(1<<15);
        int bases = read_word(10000), missing = read_word(count);
        std::vector<char> expected(count,1), actual(count,0);
        for (int i = 0; i < missing; ++i) {
            int h = read_word(count);
            for (int u = 0; u < 64; ++u)
                expected[h ^ contraction(target[0],u) ^ (contraction(target[1],u)<<6)
                         ^ (contraction(target[2],u)<<12)] = 0;
        }
        for (int i = 0; i < bases; ++i) {
            int k = read_word(6);
            check(k >= 3);
            std::vector<int> blades(k), words(1<<k);
            for (auto& v : blades) v = read_word(1<<15);
            std::array<int,3> coef{-1,-1,-1};
            for (int m = 1; m < (1<<k); ++m) {
                words[m] = words[m & (m-1)] ^ blades[std::countr_zero(unsigned(m))];
                for (int j = 0; j < 3; ++j) if (words[m] == target[j]) coef[j] = m;
            }
            for (auto c : coef) check(c >= 0);
            Quotient quotient;
            for (int j = 0; j < k; ++j) {
                int scale = 0;
                for (int o = 0; o < 3; ++o) if (coef[o] & (1<<j)) scale |= 1<<(6*o);
                for (int t = 1; t < 64; t *= 2) quotient.add(scale * contraction(blades[j],t));
            }
            std::array<int,512> lo, hi;
            for (int s = 0; s < 512; ++s) {
                lo[s] = quotient.reduce(s);
                hi[s] = quotient.reduce(s<<9);
            }
            std::vector<char> allowed(count);
            for (int r : residuals[6-k]) allowed[lo[r&511]^hi[r>>9]] = 1;
            for (int s = 0; s < count; ++s) actual[s] |= allowed[lo[s&511]^hi[s>>9]];
        }
        check(expected == actual);
        holes += std::count(expected.begin(),expected.end(),0);
    }
    int trailing;
    check(!(std::cin >> trailing) && std::cin.eof() && holes == 338816);
    std::cout << "Independent residual-rank audit: 338,816 labeled direct holes.\n";
}
