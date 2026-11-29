// Exhaust high-rank >=2 histories for three constant-rank-eight outputs at
// seven ANDs. All first-three fresh dimensions that can reach eight by gate
// five are enumerated. PROOF.md gives the general-to-finite reduction.
#include "tables.hpp"
#include <cassert>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_set>
using Forms = array<U, 3>;
bool nil(const W &w) { return !(w.x[0] | w.x[1] | w.x[2] | w.x[3]); }
int pivot(const W &w) {
  for (int i = 3; i >= 0; i--)
    if (w.x[i])
      return 64 * i + bit_width(w.x[i]) - 1;
  return -1;
}
W liftq(U q) {
  W w;
  while (q) {
    auto [i, j] = ij[countr_zero(q)];
    q &= q - 1;
    w.set((1u << i) | (1u << j));
  }
  return w;
}
struct Space {
  vector<W> truth;
  vector<Split> high;
  vector<U> low{0};
  void reduce(Split &p) const {
    for (auto &item : high)
      if (bit(p.h, pivot(item.h))) {
        p.h = p.h ^ item.h;
        p.q ^= item.q;
      }
  }
  Space() = default;
  Space(const vector<W> &t) : truth(t) {
    for (auto w : t) {
      auto f = split(w);
      reduce(f);
      if (!nil(f.h)) {
        high.push_back(f);
        sort(high.begin(), high.end(),
             [](auto a, auto b) { return pivot(a.h) > pivot(b.h); });
      } else {
        assert(find(low.begin(), low.end(), f.q) == low.end());
        auto k = low.size();
        for (size_t j = 0; j < k; j++)
          low.push_back(low[j] ^ f.q);
      }
    }
  }
  U norm(U v) const {
    U w = v;
    for (auto q : low)
      w = min(w, v ^ q);
    return w;
  }
  W canonical(W w) const {
    auto a = split(w);
    reduce(a);
    return a.h ^ liftq(norm(a.q));
  }
};
struct Solver {
  array<pair<W, U>, 16> rows{};
  array<int, 16> piv{};
  int r = 0;
  vector<U> ker{0};
  explicit Solver(const array<W, 16> &gen) {
    for (U j = 0; j < 16; j++) {
      W w = gen[j];
      U c = 1u << j;
      for (int i = 0; i < r; i++)
        if (bit(w, piv[i])) {
          w = w ^ rows[i].first;
          c ^= rows[i].second;
        }
      if (nil(w)) {
        auto n = ker.size();
        for (size_t i = 0; i < n; i++)
          ker.push_back(ker[i] ^ c);
      } else {
        int k = pivot(w), i = r++;
        while (i && piv[i - 1] < k) {
          rows[i] = rows[i - 1];
          piv[i] = piv[i - 1];
          i--;
        }
        piv[i] = k;
        rows[i] = {w, c};
      }
    }
  }
  int solve(W w) const {
    U c = 0;
    for (int i = 0; i < r; i++)
      if (bit(w, piv[i])) {
        w = w ^ rows[i].first;
        c ^= rows[i].second;
      }
    return nil(w) ? int(c) : -1;
  }
};
vector<W> allsum(vector<W> t) {
  vector<W> w(1);
  for (auto g : t) {
    auto n = w.size();
    for (size_t j = 0; j < n; j++)
      w.push_back(w[j] ^ g);
  }
  return w;
}
bool canExtend(U d, Forms t, unsigned count) {
  for (U i = 0; i < (1u << count); i++) {
    U v = d;
    for (unsigned j = 0; j < count; j++)
      if (i >> j & 1)
        v ^= t[j];
    if (!nonsingular(v))
      return false;
  }
  return true;
}

// Compute normalized product gates whose pure return generates a new full-rank
// component together with the old lows. Used=6,7 only permits exactly 8-used
// fresh directions.
vector<U> returns(const Space &sp, int used, Forms t, unsigned nt) {
  vector<U> out;
  unordered_set<U> seen;
  auto put = [&](U raw) {
    U canon = sp.norm(raw);
    if (!canon || !seen.insert(canon).second)
      return;
    for (auto q : sp.low)
      if (canExtend(canon ^ q, t, nt))
        out.push_back(canon ^ q);
  };
  if (used == 6) {
    put(blades[64][128]);
    return out;
  }
  const auto polys = allsum(sp.truth);
  auto num = polys.size();
  vector<array<Split, 8>> prod(num);
  for (size_t u = 0; u < num; u++)
    for (int j = 0; j < 8; j++) {
      auto d = split(polys[u] & lin[1 << j]);
      sp.reduce(d);
      prod[u][j] = d;
    }
  if (used == 7) {
    for (U u = 0; u < num; u++) {
      array<Split, 128> all{};
      for (U l = 1; l < 128; l++) {
        auto v = all[l & (l - 1)], w = prod[u][countr_zero(l)];
        all[l] = {v.h ^ w.h, v.q ^ w.q};
        if (nil(all[l].h))
          put(all[l].q ^ blades[l][128]);
      }
    }
    return out;
  }
  // If both factors are affine, a full-rank result needs rank >=6 in the
  // old quadratic part. Skip the entire coefficient plane otherwise.
  bool flat = false;
  for (auto q : sp.low) {
    U rows[8]{}, piv[8]{};
    int r = 0;
    for (int j = 0; j < 28; j++)
      if (q >> j & 1) {
        auto [i, k] = ij[j];
        rows[i] ^= 1u << k;
        rows[k] ^= 1u << i;
      }
    for (U v : rows)
      while (v) {
        int k = bit_width(v) - 1;
        if (piv[k])
          v ^= piv[k];
        else {
          piv[k] = v;
          r++;
          break;
        }
      }
    if (r >= 6)
      flat = true;
  }
  if (flat)
    for (U a = 1; a < 256; a++)
      for (U b = a + 1; b < 256; b++)
        if (b < (a ^ b))
          put(blades[a][b]);
  auto process = [&](U u, U v) {
    auto c = split(polys[u] & polys[v]);
    sp.reduce(c);
    array<W, 16> gen;
    for (int j = 0; j < 8; j++) {
      gen[j] = prod[v][j].h;
      gen[j + 8] = prod[u][j].h;
    }
    Solver sol(gen);
    int particular = sol.solve(c.h);
    if (particular < 0)
      return;
    array<U, 256> p{}, q{};
    for (U j = 1; j < 256; j++) {
      p[j] = p[j & (j - 1)] ^ prod[v][countr_zero(j)].q;
      q[j] = q[j & (j - 1)] ^ prod[u][countr_zero(j)].q;
    }
    for (auto free : sol.ker) {
      U z = free ^ particular, a = z & 255, b = z >> 8;
      put(c.q ^ p[a] ^ q[b] ^ blades[a][b]);
    }
  };
  for (U u = 1; u < num; u++) {
    process(u, 0);
    for (U v = u + 1; v < num; v++)
      if (v < (u ^ v))
        process(u, v);
  }
  return out;
}
struct State {
  int used;
  W f;
  auto operator<=>(const State &) const = default;
};
set<State> extend_prefix(const Space &sp, int prior, int stage) {
  auto ns = allsum(sp.truth);
  set<State> states;
  vector<W> w;
  int bound = 1 << prior;
  for (auto a : ns)
    for (int j = 0; j < bound; j++)
      w.push_back(lin[j] ^ a);
  auto add = [&](int used, W v) {
    if (stage == 4 && used < 6)
      return;
    if (stage == 3 && used < 4)
      return;
    auto f = sp.canonical(v);
    if (nil(f))
      return;
    if (stage == 3 && sp.high.empty() && nil(f & hi))
      return;
    if (stage == 4 && sp.high.size() + (!nil(f & hi)) < 2)
      return;
    if (stage == 4 && used == 6) {
      bool possible = false;
      for (auto q : sp.low) {
        if (nonsingular(q ^ blades[64][128]))
          possible = true;
        if (nil(f & hi) && nonsingular(pack(f) ^ q ^ blades[64][128]))
          possible = true;
      }
      if (!possible)
        return;
    }
    states.insert({used, f});
  };
  if (stage < 4 || prior >= 6)
    for (size_t i = 1; i < w.size(); i++)
      for (size_t j = i + 1; j < w.size(); j++)
        if (j < (i ^ j))
          add(prior, w[i] & w[j]);
  if (stage < 4 || prior + 1 >= 6)
    for (auto p : ns)
      for (size_t j = 1; j < w.size(); j++)
        add(prior + 1, (lin[bound] ^ p) & w[j]);
  for (auto p : ns)
    for (auto q : ns)
      add(prior + 2, (lin[bound] ^ p) & (lin[2 * bound] ^ q));
  return states;
}

int main() {
  init();
  vector<W> first{lin[1] & lin[2]};
  auto second = extend_prefix(Space(first), 2, 2);
  array<array<unsigned long long, 4>, 2> census{};
  // Positive control: two four-product full-rank sums sharing two products.
  // The first component is available, the second and the sum both have rank 8.
  // Full-width solver must recover an explicit known one-gate extension.
  vector<W> bank;
  for (auto [a, b] : {pair{1, 2}, pair{4, 8}, pair{16, 32}, pair{64, 128},
                      pair{1, 4}, pair{2, 16}, pair{8, 64}, pair{32, 128}})
    bank.push_back(lin[a] & lin[b]);
  // Construct a positive control directly from the target first row and two
  // alternative last-row matchings; find a second nonsingular extension.
  U first_word = 0;
  for (int j = 0; j < 4; j++)
    first_word ^= split(bank[j]).q;
  bool detected = false;
  for (unsigned a = 1; a < 256 && !detected; a++)
    for (unsigned b = a + 1; b < 256 && !detected; b++) {
      U q =
          blades[a][b] ^ split(bank[4]).q ^ split(bank[5]).q ^ split(bank[6]).q;
      if (canExtend(q, {first_word, 0, 0}, 1)) {
        vector<W> control{anf(liftq(first_word)), bank[4], bank[5], bank[6]};
        auto answers = returns(Space(control), 8, {first_word, 0, 0}, 1);
        detected = find(answers.begin(), answers.end(), q) != answers.end();
        if (!detected)
          throw runtime_error("lost planted return");
      }
    }
  if (!detected)
    throw runtime_error("missing planted control");
  for (auto &s2 : second) {
    auto w2 = first;
    w2.push_back(anf(s2.f));
    for (auto &s3 : extend_prefix(Space(w2), s2.used, 3)) {
      auto &counts = census[s3.used == 6];
      counts[0]++;
      auto w3 = w2;
      w3.push_back(anf(s3.f));
      auto fourth = extend_prefix(Space(w3), s3.used, 4);
      counts[1] += fourth.size();
      for (auto &s4 : fourth) {
        auto w4 = w3;
        w4.push_back(anf(s4.f));
        auto fifth = returns(Space(w4), s4.used, {}, 0);
        counts[2] += fifth.size();
        for (auto q : fifth) {
          auto w5 = w4;
          w5.push_back(anf(liftq(q)));
          auto sixth = returns(Space(w5), 8, {q, 0, 0}, 1);
          counts[3] += sixth.size();
        }
      }
    }
  }
  for (const auto &row : census) {
    for (auto n : row)
      cout << n << ' ';
    cout << endl;
  }
  if (census[0] != array<unsigned long long, 4>{2697, 63132, 6216, 0} ||
      census[1] != array<unsigned long long, 4>{63, 255057, 61896, 0})
    throw runtime_error("unexpected two-high return census");
}
