// Bound the reach of every application of the output-projection recurrence
// that starts solely from scalar and pair gate lower bounds. Every pair gets
// a constructive affine-product upper bound verified by residual ranks.
// The propagated values are upper bounds on this proof method, not upper
// bounds on unrestricted circuit complexity of the larger spaces.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>

using U = unsigned;
using Rows = std::vector<U>;
using Mat = std::array<U, 5>;
U rank(const Rows &rows) {
    Mat b{};
    U r = 0;
    for (U x : rows)
        while (x) {
            U q = std::bit_width(x) - 1;
            if (b[q])
                x ^= b[q];
            else {
                b[q] = x;
                r++;
                break;
            }
        }
    return r;
}
Rows basis(const Rows &rows) {
    Mat b{};
    Rows rr;
    for (U x : rows)
        while (x) {
            U q = std::bit_width(x) - 1;
            if (b[q])
                x ^= b[q];
            else {
                b[q] = x;
                rr.push_back(x);
                break;
            }
        }
    return rr;
}
U matmul(const Mat &A, U x) {
    U z = 0;
    for (U i = 0; i < 5; i++)
        if (x >> i & 1)
            z ^= A[i];
    return z;
}
std::array<std::array<int, 32>, 512> pre;
std::array<U, 512> hRank;
std::array<std::vector<Rows>, 6> subspaces;
// RREF with most-significant pivots and zeros in earlier pivot positions.
void enumsp(U m, const Rows &rr, U size, std::vector<Rows> &out) {
    out.push_back(rr);
    for (U p = rr.empty() ? 0 : std::bit_width(rr.back()); p < size; p++)
        for (U x = (1u << p); x < (2u << p); x++)
            if (!(m & x)) {
                auto rs = rr;
                rs.push_back(x);
                enumsp(m | (1u << p), rs, size, out);
            }
}
// Select a left subspace where the two inverse pairings admit the same
// right dual basis. Only the direct residual-rank test is needed to justify
// the resulting upper bound. The inverse pairings guide the construction.
U shared_products(U a, U b) {
    Rows points;
    for (U x = 1; x < 32; x++)
        if (pre[a][x] >= 0 && pre[b][x] >= 0)
            points.push_back(x);
    auto I = basis(points);
    U t = I.size();
    Mat A{}, B{}, D{};
    for (U i = 0; i < t; i++)
        for (U j = 0; j < t; j++) {
            A[i] |= (std::popcount(U(pre[a][I[i]]) & I[j]) & 1) << j;
            B[i] |= (std::popcount(U(pre[b][I[i]]) & I[j]) & 1) << j;
        }
    for (U i = 0; i < t; i++)
        D[i] = A[i] ^ B[i];
    auto rankm = [](Mat m) { return rank(Rows(m.begin(), m.end())); };
    const U upper = std::min({rankm(A), rankm(B), (2 * t - rankm(D)) / 2});
    for (auto &X : subspaces[t]) {
        if (X.size() > upper)
            continue;
        Rows combined;
        for (U x : X)
            combined.push_back(matmul(D, x));
        auto dr = rank(combined);
        for (U x : X)
            combined.push_back(matmul(A, x));
        if (rank(combined) >= X.size() + dr) {
            Rows Y;
            for (U j = 0; j < X.size(); j++) {
                bool found = false;
                for (U y = 1; y < (1u << t); y++) {
                    bool ok = true;
                    for (U i = 0; i < X.size(); i++)
                        if ((std::popcount(matmul(D, X[i]) & y) & 1) ||
                            (std::popcount(matmul(A, X[i]) & y) & 1) != (i == j)) {
                            ok = false;
                            break;
                        }
                    if (ok) {
                        Y.push_back(y);
                        found = true;
                        break;
                    }
                }
                if (!found)
                    throw std::logic_error("missing paired factor");
            }
            Mat residualA{}, residualB{};
            for (U j = 0; j < 5; j++) {
                residualA[j] = a >> j & 31;
                residualB[j] = b >> j & 31;
            }
            for (U j = 0; j < X.size(); j++) {
                U left = 0, right = 0;
                for (U i = 0; i < t; i++) {
                    if (X[j] >> i & 1)
                        left ^= I[i];
                    if (Y[j] >> i & 1)
                        right ^= I[i];
                }
                for (U k = 0; k < 5; k++)
                    if (left >> k & 1) {
                        residualA[k] ^= right;
                        residualB[k] ^= right;
                    }
            }
            if (rankm(residualA) + X.size() != hRank[a] || rankm(residualB) + X.size() != hRank[b])
                throw std::logic_error("physical bilinear summands fail");
            return X.size();
        }
    }
    throw std::logic_error("missing empty subspace");
}
static U pack[512][9][512], offsets[512], spaceSize[512];

using Counts = std::array<unsigned, 16>;
static U polarRank(U w) {
    U base[5]{}, rk = 0;
    for (int j = 0; j < 5; j++) {
        U v = w >> j & 31;
        while (v) {
            U p = std::bit_width(v) - 1;
            if (base[p])
                v ^= base[p];
            else {
                base[p] = v;
                rk++;
                break;
            }
        }
    }
    return rk;
}
void require(bool ok) {
    if (!ok)
        throw std::logic_error("unexpected census");
}
U extract(U x, U mask) {
    U z = 0, place = 1;
    while (mask) {
        U l = mask & -mask;
        if (x & l)
            z |= place;
        place *= 2;
        mask ^= l;
    }
    return z;
}
U deposit(U x, U mask) {
    U z = 0;
    while (mask) {
        U l = mask & -mask;
        if (x & 1)
            z |= l;
        x >>= 1;
        mask ^= l;
    }
    return z;
}
int main() {
    for (U d = 0; d <= 5; d++) {
        enumsp(0, {}, d, subspaces[d]);
        std::sort(subspaces[d].begin(), subspaces[d].end(),
                  [](auto &a, auto &b) { return a.size() > b.size(); });
    }
    for (U w = 0; w < 512; w++) {
        Mat a;
        for (U j = 0; j < 5; j++)
            a[j] = w >> j & 31;
        pre[w].fill(-1);
        for (U x = 0; x < 32; x++)
            pre[w][matmul(a, x)] = x;
        hRank[w] = rank(Rows(a.begin(), a.end()));
    }
    static unsigned char high[512][512];
    U checked = 0;
    for (U a = 1; a < 512; a++)
        for (U b = a + 1; b < 512; b++)
            if (b < (a ^ b)) {
                U c = a ^ b;
                std::array<U, 3> tags{a, b, c};
                U hi = 10;
                for (U i = 0; i < 3; i++) {
                    U u = tags[i], v = tags[(i + 1) % 3];
                    U s = shared_products(u, v);
                    hi = std::min(hi, hRank[u] + hRank[v] - s);
                }
                for (U x : tags)
                    for (U y : tags)
                        if (x != y)
                            high[x][y] = hi;
                checked++;
            }
    require(checked == 43435);
    for (U w = 0; w < 512; ++w)
        require(hRank[w] == polarRank(w));
    std::array<U, 10> dims{};
    for (U m = 0; m < 512; ++m) {
        U shift = 0;
        for (U p = 0; p < 9; p++)
            if (m >> p & 1) {
                U free = (~m) & ((1u << p) - 1);
                for (U x = 0; x < 512; x++)
                    pack[m][p][x] = extract(x, free) << shift;
                shift += std::popcount(free);
            }
        U d = std::popcount(m);
        offsets[m] = dims[d];
        spaceSize[m] = 1u << shift;
        dims[d] += spaceSize[m];
    }
    const std::array<U, 10> gaussian{1,       511,    43435, 788035, 3309747,
                                     3309747, 788035, 43435, 511,    1};
    require(dims == gaussian);
    std::vector<unsigned char> prev;
    for (U d = 1; d <= 9; d++) {
        std::vector<unsigned char> next(dims[d]);
        Counts hist{};
        std::array<unsigned, 512> terminal{};
        for (U m = 1; m < 512; m++)
            if (std::popcount(m) == static_cast<int>(d)) {
                std::array<U, 9> piv{}, free{}, sh{};
                U k = 0, s = 0;
                for (U p = 0; p < 9; p++)
                    if (m >> p & 1) {
                        piv[k] = p;
                        sh[k] = s;
                        free[k] = ((1u << p) - 1) & ~m;
                        s += std::popcount(free[k]);
                        k++;
                    }
                std::array<std::vector<U>, 9> rows;
                for (U i = 0; i < d; i++)
                    for (U t = 0; t < (1u << std::popcount(free[i])); t++)
                        rows[i].push_back((1u << piv[i]) | deposit(t, free[i]));
                for (U code = 0; code < spaceSize[m]; code++) {
                    std::array<U, 9> rr;
                    for (U i = 0; i < d; i++)
                        rr[i] = rows[i][(code >> sh[i]) & (rows[i].size() - 1)];
                    U bound = 0;
                    if (d == 1)
                        bound = hRank[rr[0]];
                    else if (d == 2)
                        bound = high[rr[0]][rr[1]];
                    else {
                        U mn = 255, mx = 0;
                        // Let p be the first nonzero coordinate of a hyperplane
                        // normal in the current row basis. Remove row p and add
                        // it to precisely the later rows selected by the normal.
                        // The remaining rows are already reduced for the new
                        // pivot mask. Their packed index changes by XOR.
                        for (U p = 0; p < d; p++) {
                            U sm = m ^ (1u << piv[p]), base = 0;
                            for (U i = 0; i < d; i++)
                                if (i != p)
                                    base |= pack[sm][piv[i]][rr[i]];
                            U branch[256];
                            branch[0] = base;
                            U n = 1;
                            for (U i = p + 1; i < d; i++) {
                                U delta = pack[sm][piv[i]][rr[p]];
                                for (U j = 0; j < n; j++)
                                    branch[n + j] = branch[j] ^ delta;
                                n *= 2;
                            }
                            for (U j = 0; j < n; j++) {
                                U b = prev[offsets[sm] + branch[j]];
                                mn = std::min(mn, b);
                                mx = std::max(mx, b);
                            }
                        }
                        bound = std::max(mn + 1, mx);
                    }
                    next[offsets[m] + code] = bound;
                    hist[bound]++;
                    if (d == 8) {
                        for (U c = 1; c < 512; c++) {
                            bool ann = true;
                            for (U i = 0; i < d; i++)
                                ann &= !(std::popcount(c & rr[i]) & 1);
                            if (ann)
                                terminal[c] = bound;
                        }
                    }
                }
            }
        std::printf("dim %u, %u spaces:", d, dims[d]);
        for (U k = 0; k < hist.size(); k++)
            if (hist[k])
                std::printf(" %u=%u", k, hist[k]);
        std::puts("");
        std::fflush(stdout);
        if (d == 8) {
            U quintics[] = {37, 41, 47, 55, 59, 61}, count = 0;
            for (U c = 1; c < 512; c++) {
                bool expected = false;
                for (U p : quintics) {
                    U v = c;
                    while (std::bit_width(v) >= 6)
                        v ^= p << (std::bit_width(v) - 6);
                    expected |= v == 0;
                }
                for (U v : {151u, 233u, 302u, 315u, 441u, 466u})
                    expected |= v == c;
                require(terminal[c] == (expected ? 11 : 10));
                count += expected;
            }
            require(count == 96);
            std::puts("Even with the constructive upper values at every two-output leaf, exactly "
                      "the specified 96 terminal columns reach 11.");
        }
        prev.swap(next);
    }
}
