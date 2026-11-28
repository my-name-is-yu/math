// Truth tables and squarefree ANF coordinates on eight Boolean inputs.
// Four 64-bit words cover all 256 points. Integer bit j in a point is input j.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdint>
#include <vector>
using namespace std;
struct W {
  array<uint64_t, 4> x{};
  auto operator<=>(const W &) const = default;
  W operator^(const W &b) const {
    W w;
    for (int i = 0; i < 4; i++)
      w.x[i] = x[i] ^ b.x[i];
    return w;
  }
  W operator&(const W &b) const {
    W w;
    for (int i = 0; i < 4; i++)
      w.x[i] = x[i] & b.x[i];
    return w;
  }
  int wt() const {
    int n = 0;
    for (auto y : x)
      n += popcount(y);
    return n;
  }
  void set(int j) { x[j >> 6] |= uint64_t(1) << (j % 64); }
};
W anf(W w) {
  constexpr uint64_t lo[] = {0x5555555555555555, 0x3333333333333333,
                             0x0f0f0f0f0f0f0f0f, 0x00ff00ff00ff00ff,
                             0x0000ffff0000ffff, 0x00000000ffffffff};
  for (auto &y : w.x)
    for (int k = 0; k < 6; k++)
      y ^= (y & lo[k]) << (1 << k);
  w.x[1] ^= w.x[0];
  w.x[3] ^= w.x[2];
  w.x[2] ^= w.x[0];
  w.x[3] ^= w.x[1];
  return w;
}
struct Hash {
  size_t operator()(const W &w) const {
    return w.x[0] ^ (w.x[1] * 0x9e3779b97f4a7c15ULL) ^
           (w.x[2] * 0x517cc1b727220a95ULL) ^ (w.x[3] * 0x85ebca77c2b2ae63ULL);
  }
};
bool bit(W w, int x) { return (w.x[x >> 6] >> (x % 64)) & 1; }
array<W, 256> lin;
W hi;
array<pair<int, int>, 28> ij;
using U = uint32_t;
U pack(W w) {
  U q = 0;
  for (U k = 0; k < 28; k++) {
    auto [i, j] = ij[k];
    if (bit(w, (1 << i) | (1 << j)))
      q |= 1u << k;
  }
  return q;
}
struct Split {
  W h;
  U q;
};
Split split(W w) {
  w = anf(w);
  return {w & hi, pack(w)};
}
array<array<U, 256>, 256> blades;
bool nonsingular(U q) {
  unsigned p[8]{}, rows[8]{};
  while (q) {
    unsigned b = countr_zero(q);
    q &= q - 1;
    auto [i, j] = ij[b];
    rows[i] |= 1u << j;
    rows[j] |= 1u << i;
  }
  for (U x : rows) {
    while (x) {
      int k = bit_width(x) - 1;
      if (!p[k]) {
        p[k] = x;
        break;
      }
      x ^= p[k];
    }
    if (!x)
      return false;
  }
  return true;
}
void init() {
  int k = 0;
  for (int i = 0; i < 8; i++)
    for (int j = i + 1; j < 8; j++)
      ij[k++] = {i, j};
  for (int i = 0; i < 256; i++) {
    for (int x = 0; x < 256; x++)
      if (popcount((unsigned)(i & x)) & 1)
        lin[i].set(x);
    if (popcount((unsigned)i) > 2)
      hi.set(i);
  }
  for (int i = 0; i < 256; i++)
    for (int j = 0; j < 256; j++)
      blades[i][j] = pack(anf(lin[i] & lin[j]));
}
