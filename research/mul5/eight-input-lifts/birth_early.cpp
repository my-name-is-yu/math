// Check every birth following one or two independent flat products. Their
// factors and the two new input-linear parts fit in six coordinates. Also
// check the Boolean fiber bounds and the weights of alternating normal forms.
// The reduction from an arbitrary circuit to these prefixes is in PROOF.md.
#include "tables.hpp"
#include <iostream>
#include <stdexcept>

void check_prefix(const vector<W> &prefix) {
  vector<W> old;
  for (unsigned x = 0; x < 64; ++x)
    old.push_back(lin[x]);
  for (auto g : prefix) {
    auto size = old.size();
    for (unsigned i = 0; i < size; ++i)
      old.push_back(old[i] ^ g);
  }
  unsigned high = 0;
  for (unsigned a = 1; a < old.size(); ++a)
    for (unsigned b = a + 1; b < old.size(); ++b) {
      if (b >= (a ^ b))
        continue;
      auto gate = old[a] & old[b];
      if ((anf(gate) & hi) == W{})
        continue;
      ++high;
      auto paid = lin[a & 63] & lin[b & 63];
      bool light = false;
      for (auto available : old) {
        auto wt = (gate ^ available).wt(), wp = (gate ^ available ^ paid).wt();
        if (min({wt, 256 - wt, wp, 256 - wp}) < 64) {
          light = true;
          break;
        }
      }
      if (!light)
        throw runtime_error(
            "early birth with no certified light representative");
    }
  if (!high)
    throw runtime_error("empty high census");
  cout << "Early birth, " << prefix.size() << " prefix products: " << high
       << " high planes\n";
}

int main() {
  init();
  auto ab = lin[1] & lin[2];
  check_prefix({ab});
  check_prefix({ab, lin[1] & lin[4]});
  check_prefix({ab, lin[4] & lin[8]});
  W q;
  for (unsigned r = 0; r <= 4; ++r) {
    if (r)
      q = q ^ (lin[1 << (2 * r - 2)] & lin[1 << (2 * r - 1)]);
    int minimum = 256;
    for (auto l : lin) {
      int w = (q ^ l).wt();
      minimum = min({minimum, w, 256 - w});
    }
    if (minimum != 128 - (128 >> r))
      throw runtime_error("weight of rank normal form");
  }
  for (unsigned x = 0; x < 64; ++x) {
    bool p = x & 1, q = x & 2, h = x & 4, a = x & 8, b = x & 16, c = x & 32;
    bool z = ((p ^ (a & h)) & (q ^ (b & h))) ^ (c & h);
    int sum = int(z) + (z ^ p) + (z ^ q) + (z ^ p ^ q ^ 1);
    if (sum > 1 + 2 * h || (a && !b && !c && sum > 1 + 2 * (h & q)))
      throw runtime_error("four-fiber identity");
  }
}
