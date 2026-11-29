// Check every factor plane above four disjoint quadratic products, without
// quotienting by block symmetries. Only the first return after birth is tested.
#include "tables.hpp"
#include <iostream>
#include <map>
#include <set>
int main() {
  array<W, 12> terms{};
  for (int x = 0; x < 256; x++)
    for (int i = 0; i < 8; i++)
      if (x >> i & 1)
        terms[i].set(x);
  for (int i = 0; i < 4; i++)
    terms[8 + i] = terms[2 * i] & terms[2 * i + 1];
  array<W, 4096> old{};
  for (int m = 1; m < 4096; m++)
    old[m] = old[m & (m - 1)] ^ terms[countr_zero(unsigned(m))];
  W high{}, shadow{};
  for (int m = 0; m < 256; m++) {
    if (popcount(unsigned(m)) > 2)
      high.set(m);
    if (popcount(unsigned(m)) == 2 &&
        (m != 3 && m != 12 && m != 48 && m != 192))
      shadow.set(m);
  }
  set<W> cheap;
  for (int a = 0; a < 256; a++)
    for (int b = 0; b < 256; b++)
      cheap.insert(anf(old[a] & old[b]) & shadow);
  // Independent replay of every literal factor plane; no block-orbit cache.
  // For a change (a,b) -> (a,a+b), the products of the linear parts differ
  // by an available linear term. It is enough to use one paid product.
  map<W, set<W>> collisions;
  long long pairs = 0, bad = 0, stubborn = 0, cases = 0;
  for (unsigned a = 1; a < 4096; a++)
    for (unsigned b = a + 1; b < 4096; b++)
      if (b < (a ^ b) && b >= 256) {
        auto gate = old[a] & old[b];
        auto paid = old[a & 255] & old[b & 255];
        bool light = false;
        ++cases;
        for (const auto &w : old) {
          int x = (gate ^ w).wt(), y = (gate ^ w ^ paid).wt();
          if (min({x, 256 - x, y, 256 - y}) < 64) {
            light = true;
            break;
          }
        }
        if (!light) {
          auto h = anf(gate);
          if ((h & high) != W{}) {
            stubborn++;
            collisions[h & high].insert(h & shadow);
          }
        }
      }
  for (auto &[h, v] : collisions)
    for (auto a : v)
      for (auto b : v)
        if (a < b) {
          pairs++;
          if (!cheap.contains(a ^ b))
            bad++;
        }
  if (cases != 2783360 || stubborn != 915072 || collisions.size() != 547008 ||
      pairs != 701568 || bad)
    return 1;
  cout << "cases " << cases << " stubborn " << stubborn << " high "
       << collisions.size() << " pairs " << pairs << " bad " << bad << endl;
}
