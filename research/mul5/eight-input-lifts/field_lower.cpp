// Independent 8-input flat lower bound. The search covers every
// seven-affine-product representation of the three field bits. It does not
// enumerate nonlinear intermediate gates. A polar form is its symmetric 8 by 8
// binary matrix, one byte per row.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using Matrix = std::uint64_t;
using Words = std::vector<unsigned>;

void require(bool ok, const char *why) {
  if (!ok)
    throw std::runtime_error(why);
}
Matrix blade(unsigned a, unsigned b) {
  Matrix q = 0;
  for (int i = 0; i < 8; ++i) {
    unsigned row = ((a >> i & 1) ? b : 0) ^ ((b >> i & 1) ? a : 0);
    q |= Matrix(row) << (8 * i);
  }
  return q;
}
Words basis(Matrix q) {
  std::array<unsigned, 8> piv{};
  Words rows;
  for (int i = 0; i < 8; ++i, q >>= 8) {
    unsigned r = q & 255;
    while (r) {
      int j = std::countr_zero(r);
      if (!piv[j]) {
        piv[j] = r;
        rows.push_back(r);
        break;
      }
      r ^= piv[j];
    }
  }
  return rows;
}
unsigned rank(Matrix q) {
  std::array<unsigned, 8> piv{};
  unsigned count = 0;
  for (int i = 0; i < 8; ++i, q >>= 8) {
    unsigned r = q & 255;
    while (r) {
      int j = std::countr_zero(r);
      if (!piv[j]) {
        piv[j] = r;
        ++count;
        break;
      }
      r ^= piv[j];
    }
  }
  return count;
}
Words span(const Words &rows) {
  Words out{0};
  for (unsigned row : rows) {
    auto size = out.size();
    for (unsigned i = 0; i < size; ++i)
      out.push_back(out[i] ^ row);
  }
  return out;
}
unsigned multiply(unsigned a, unsigned b) {
  unsigned v = 0;
  while (b) {
    if (b & 1)
      v ^= a;
    b >>= 1;
    a <<= 1;
    if (a & 16)
      a ^= 0b10011;
  }
  return v;
}
std::array<Matrix, 3> target() {
  std::array<Matrix, 3> q{};
  for (unsigned i = 0; i < 4; ++i)
    for (unsigned j = 0; j < 4; ++j) {
      auto f = multiply(1 << i, 1 << j);
      for (unsigned k = 0; k < 3; ++k)
        if (f >> k & 1)
          q[k] ^= blade(1 << i, 1 << (4 + j));
    }
  return q;
}
std::vector<Matrix> singletons(Matrix q,
                               const std::unordered_set<Matrix> &blades) {
  // For q = L+M of rank four, the factor plane of L lies in image(q),
  // as the two factor planes together have dimension exactly four.
  auto vectors = span(basis(q));
  require(vectors.size() == 16, "two-blade form was not rank four");
  std::vector<Matrix> out;
  for (unsigned a : vectors)
    for (unsigned b : vectors)
      if (a < b && b < (a ^ b)) {
        Matrix l = blade(a, b);
        if (blades.contains(q ^ l))
          out.push_back(l);
      }
  require(out.size() == 20, "incorrect number of first summands");
  return out;
}

int main() {
  auto [p, q, r] = target();
  for (Matrix f : {p, q, r, p ^ q, p ^ r, q ^ r, p ^ q ^ r})
    require(rank(f) == 8, "rank-eight condition");
  std::unordered_set<Matrix> blades;
  for (unsigned a = 1; a < 256; ++a)
    for (unsigned b = a + 1; b < 256; ++b)
      blades.insert(blade(a, b));
  require(blades.size() == 10795, "missing blades");

  // Rows indexed by the 7 nonzero output combinations must each use >=4
  // gates. Each nonzero gate column is counted four times. Hence every row
  // has weight four and all columns are nonzero. The invertible Walsh
  // transform then implies that each nonzero column occurs exactly once.
  // In the first two output bits the column groups have sizes 2,2,2,1.
  // Let A be the sum in group (1,1). Its partners are p+A and q+A.
  // Since p and q have rank eight, all three sums have rank exactly four.
  std::vector<unsigned> patterns;
  for (unsigned pat = 0; pat < 64; ++pat) {
    Matrix f = 0;
    int k = 0;
    for (int i = 0; i < 4; ++i)
      for (int j = i + 1; j < 4; ++j, ++k)
        if (pat >> k & 1)
          f ^= blade(1 << i, 1 << j);
    if (rank(f) == 4)
      patterns.push_back(pat);
  }
  require(patterns.size() == 28, "four-dimensional full-rank forms");

  unsigned spaces = 0, rank4 = 0, split_p = 0, joint = 0;
  std::uint64_t tests = 0, hits = 0, control = 0;
  for (unsigned pivots = 1; pivots < 256; ++pivots)
    if (std::popcount(pivots) == 4) {
      std::array<unsigned, 4> identity{};
      std::vector<std::pair<unsigned, unsigned>> free;
      unsigned row = 0;
      for (unsigned col = 0; col < 8; ++col)
        if (pivots >> col & 1) {
          identity[row] = 1 << col;
          for (unsigned j = col + 1; j < 8; ++j)
            if (!(pivots >> j & 1))
              free.push_back({row, 1 << j});
          ++row;
        }
      for (unsigned assignment = 0; assignment < (1u << free.size());
           ++assignment) {
        auto rows = identity;
        for (unsigned bits = assignment; bits; bits &= bits - 1) {
          auto [i, u] = free[std::countr_zero(bits)];
          rows[i] |= u;
        }
        ++spaces;
        std::array<Matrix, 64> form{};
        unsigned n = 1;
        for (int i = 0; i < 4; ++i)
          for (int j = i + 1; j < 4; ++j) {
            Matrix g = blade(rows[i], rows[j]);
            for (unsigned m = 0; m < n; ++m)
              form[n + m] = form[m] ^ g;
            n *= 2;
          }
        for (unsigned pattern : patterns) {
          Matrix a = form[pattern];
          ++rank4;
          if (rank(a ^ p) != 4)
            continue;
          ++split_p;
          if (rank(a ^ q) != 4)
            continue;
          ++joint;
          auto left = singletons(a ^ p, blades);
          auto right = singletons(a ^ q, blades);
          auto shared = singletons(a, blades);
          // Each two-blade group contributes exactly one of its summands
          // to output three. The unused (0,0,1) gate must supply the rest.
          Matrix planted = 0;
          if (!control) {
            for (auto x : left)
              for (auto y : right)
                for (auto z : shared) {
                  if (planted)
                    continue;
                  Matrix f0 = x ^ y ^ z;
                  if (rank(f0) != 6 || rank(f0 ^ p) != 6 || rank(f0 ^ q) != 6 ||
                      rank(f0 ^ p ^ q) != 6)
                    continue;
                  for (auto e : blades) {
                    Matrix f = f0 ^ e;
                    if (rank(f) == 8 && rank(f ^ p) == 8 && rank(f ^ q) == 8 &&
                        rank(f ^ p ^ q) == 8) {
                      planted = f;
                      break;
                    }
                  }
                }
          }
          for (auto x : left)
            for (auto y : right)
              for (auto z : shared) {
                ++tests;
                hits += blades.contains(r ^ x ^ y ^ z);
                if (planted)
                  control += blades.contains(planted ^ x ^ y ^ z);
              }
        }
      }
    }
  require(spaces == 200787 && rank4 == 28u * spaces,
          "incomplete rank-four cover");
  require(split_p == 91392 && joint == 1088 && tests == 8704000,
          "unexpected split counts");
  require(control > 0, "failed independent planted completion");
  std::cout << "four-spaces " << spaces << ", rank-four forms " << rank4
            << ", split first row " << split_p << ", split both " << joint
            << ", third-row trials " << tests << ", solutions " << hits
            << ", planted positive-control hits " << control << "\n";
  require(!hits, "found a seven-product representation");
}
