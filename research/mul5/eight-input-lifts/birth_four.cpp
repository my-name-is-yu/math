// Check nonfeedback high-part collisions above every normalized three-blade
// prefix on eight inputs. Writes the 768 remaining repairs for an independent
// truth-table check. The circuit-to-prefix reduction is stated in PROOF.md.
#include "tables.hpp"
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
struct Entry {
  U q, oper;
};
struct Stats {
  int prefixes = 0;
  uint64_t births = 0, collisions = 0, noncheap = 0, fail = 0;
};
Stats stats;
ofstream badlog;
void test(array<pair<int, int>, 3> ab, unsigned core) {
  array<W, 8> ds{};
  array<U, 8> qs{};
  for (U d = 1; d < 8; d++) {
    auto [a, b] = ab[countr_zero(d)];
    ds[d] = ds[d & (d - 1)] ^ (lin[a] & lin[b]);
    qs[d] = qs[d & (d - 1)] ^ blades[a][b];
  }
  for (U i = 1; i < 8; i++)
    if (qs[i] == 0)
      return;
  auto norm = [&](U q) {
    U v = q;
    for (auto x : qs)
      v = min(v, q ^ x);
    return v;
  };
  unordered_set<U> cheap;
  for (auto &row : blades)
    for (U q : row)
      cheap.insert(norm(q));
  array<array<Split, 8>, 8> cd;
  array<array<Split, 256>, 8> dl;
  for (U a = 0; a < 8; a++) {
    for (U b = 0; b < 8; b++)
      cd[a][b] = split(ds[a] & ds[b]);
    for (U b = 0; b < 256; b++)
      dl[a][b] = split(ds[a] & lin[b]);
  }
  array<W, 2048> old{};
  for (U a = 0; a < 2048; a++)
    old[a] = lin[a & 255] ^ ds[a >> 8];
  auto gate = [&](U a, U b) {
    auto c = cd[a >> 8][b >> 8], v = dl[a >> 8][b & 255],
         u = dl[b >> 8][a & 255];
    return Split{c.h ^ v.h ^ u.h, c.q ^ v.q ^ u.q ^ blades[a & 255][b & 255]};
  };
  auto light = [&](U a, U b) {
    W g = old[a] & old[b];
    for (auto [p, q] : {pair{a, b}, pair{a, a ^ b}, pair{b, a ^ b}}) {
      W D = lin[p & 255] & lin[q & 255];
      for (auto f : old) {
        int u = (g ^ f).wt(), v = (g ^ f ^ D).wt();
        if (min({u, v, 256 - u, 256 - v}) < 64)
          return true;
      }
    }
    return false;
  };
  unordered_map<W, vector<Entry>, Hash> classes;
  for (U a = 1; a < 2048; a++)
    for (U b = a + 1; b < 2048; b++)
      if (b < (a ^ b) && b >= 256) {
        auto [h, q] = gate(a, b);
        if (h != W{})
          classes[h].push_back({q, (a << 11) | b});
      }
  unordered_set<U> used;
  auto birth = [&](U a, U b) {
    array<U, 3> k{a, b, a ^ b};
    sort(k.begin(), k.end());
    U id = (k[0] << 11) | k[1];
    if (!used.insert(id).second)
      return;
    auto [h, q] = gate(a, b);
    if (h == W{} || light(a, b))
      return;
    stats.births++;
    auto &row = classes.at(h);
    for (auto e : row) {
      auto diff = norm(q ^ e.q);
      if (!diff)
        continue;
      stats.collisions++;
      if (cheap.contains(diff))
        continue;
      if (none_of(qs.begin(), qs.end(),
                  [&](U d) { return nonsingular(diff ^ d); }))
        continue;
      stats.noncheap++;
      if (!light(e.oper >> 11, e.oper & 2047)) {
        stats.fail++;
        for (auto [x, y] : ab)
          badlog << x << ' ' << y << ' ';
        badlog << a << ' ' << b << ' ' << (e.oper >> 11) << ' '
               << (e.oper & 2047) << ' ' << diff << '\n';
      }
    }
  };
  U oldmask = (1u << core) - 1;
  for (U a = 1; a < 2048; a++)
    if ((a & 255) <= oldmask)
      for (U b = a + 1; b < 2048; b++)
        if ((b & 255) <= oldmask && b < (a ^ b))
          birth(a, b);
  for (U a = 1; a < 2048; a++)
    if ((a & 255) <= oldmask)
      for (U d = 0; d < 8; d++)
        birth(a, (1u << core) | (d << 8));
  for (U p = 0; p < 8; p++)
    for (U q = 0; q < 8; q++)
      birth((1u << core) | (p << 8), (2u << core) | (q << 8));
  stats.prefixes++;
}
int main(int argc, char **argv) {
  if (argc != 2)
    throw runtime_error("expected the output path for the collision manifest");
  badlog.open(argv[1]);
  if (!badlog)
    throw runtime_error("cannot open collision manifest");
  init();
  for (unsigned s : {3u, 4u}) {
    array<pair<int, int>, 3> p{pair{1, 2}, (s == 3 ? pair{1, 4} : pair{4, 8}),
                               pair{0, 0}};
    unsigned stop = 1 << s;
    for (unsigned a = 1; a < stop; a++)
      for (unsigned b = a + 1; b < stop; b++)
        if (b < (a ^ b)) {
          p[2] = {a, b};
          test(p, s);
        }
    for (unsigned a = 1; a < stop; a++) {
      p[2] = {a, stop};
      test(p, s + 1);
    }
    p[2] = {stop, 2 * stop};
    test(p, s + 2);
  }
  if (stats.prefixes != 61 || stats.births != 17419 ||
      stats.collisions != 2706032 || stats.noncheap != 768 || stats.fail != 768)
    throw runtime_error("birth-four census differs");
  cout << "Birth four: prefixes, stubborn births, collisions, rank-eight "
          "repairs, manifest size: "
       << stats.prefixes << " " << stats.births << " " << stats.collisions
       << " " << stats.noncheap << " " << stats.fail << endl;
}
