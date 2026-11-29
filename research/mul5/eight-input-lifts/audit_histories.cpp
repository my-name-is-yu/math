// Independently regenerate normalized prefixes and test the sixth gate by
// fixing each left factor and solving for every right factor. The reduction
// from arbitrary circuits to these prefixes is documented in PROOF.md.
#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

using Quad = uint32_t;
using Compact = unsigned __int128;

struct Table {
  std::array<uint64_t, 4> words{};
  auto operator<=>(const Table &) const = default;
  bool get(int b) const { return words[b / 64] >> (b % 64) & 1; }
  void set(int b) { words[b / 64] |= uint64_t(1) << (b % 64); }
  explicit operator bool() const {
    return words[0] || words[1] || words[2] || words[3];
  }
  Table operator^(const Table &f) const {
    return {{words[0] ^ f.words[0], words[1] ^ f.words[1],
             words[2] ^ f.words[2], words[3] ^ f.words[3]}};
  }
  Table operator&(const Table &f) const {
    return {{words[0] & f.words[0], words[1] & f.words[1],
             words[2] & f.words[2], words[3] & f.words[3]}};
  }
  void operator^=(const Table &f) { *this = *this ^ f; }

  int pivot() const {
    for (int i = 3; i >= 0; --i) {
      if (words[i])
        return 64 * i + 63 - std::countl_zero(words[i]);
    }
    return -1;
  }
};

std::array<std::pair<int, int>, 28> pairs;
std::array<Table, 256> linear;
Table high_mask;

Table mobius(Table truth) {
  constexpr uint64_t lo[] = {0x5555555555555555, 0x3333333333333333,
                             0x0f0f0f0f0f0f0f0f, 0x00ff00ff00ff00ff,
                             0x0000ffff0000ffff, 0x00000000ffffffff};
  for (auto &w : truth.words)
    for (int i = 0; i < 6; ++i)
      w ^= (w & lo[i]) << (1 << i);
  for (int stride : {1, 2})
    for (int i = 0; i < 4; ++i)
      if (i & stride)
        truth.words[i] ^= truth.words[i ^ stride];
  return truth;
}

struct Polynomial {
  Table high;
  Quad quadratic;
};

Polynomial split(Table truth) {
  auto a = mobius(truth);
  Quad q = 0;
  for (unsigned k = 0; k < pairs.size(); ++k) {
    auto [i, j] = pairs[k];
    if (a.get((1 << i) | (1 << j)))
      q |= 1U << k;
  }
  return {a & high_mask, q};
}

Table truth(Polynomial p) {
  for (unsigned k = 0; k < pairs.size(); ++k) {
    auto [i, j] = pairs[k];
    if (p.quadratic >> k & 1)
      p.high.set((1 << i) | (1 << j));
  }
  return mobius(p.high);
}

bool nonsingular(Quad q) {
  unsigned rows[8]{};
  for (; q; q &= q - 1) {
    auto [i, j] = pairs[std::countr_zero(q)];
    rows[i] |= 1U << j;
    rows[j] |= 1U << i;
  }
  for (int column = 0; column < 8; ++column) {
    int p = column;
    while (p < 8 && !(rows[p] >> column & 1))
      ++p;
    if (p == 8)
      return false;
    std::swap(rows[p], rows[column]);
    for (int row = column + 1; row < 8; ++row)
      if (rows[row] >> column & 1)
        rows[row] ^= rows[column];
  }
  return true;
}

struct Space {
  std::vector<Table> gates;
  std::map<int, Polynomial, std::greater<>> old_high;
  std::vector<Quad> old_low{0};

  Polynomial reduce(Polynomial q) const {
    for (const auto &[pivot, row] : old_high) {
      if (q.high.get(pivot)) {
        q.high ^= row.high;
        q.quadratic ^= row.quadratic;
      }
    }
    return q;
  }

  explicit Space(std::vector<Table> values) : gates(std::move(values)) {
    for (auto f : gates) {
      auto p = reduce(split(f));
      if (p.high)
        old_high.emplace(p.high.pivot(), p);
      else {
        if (std::find(old_low.begin(), old_low.end(), p.quadratic) !=
            old_low.end())
          throw std::logic_error("dependent gate");
        for (unsigned i = 0, n = old_low.size(); i < n; ++i)
          old_low.push_back(old_low[i] ^ p.quadratic);
      }
    }
  }

  Quad coset(Quad q) const {
    Quad key = q;
    for (auto v : old_low)
      key = std::min(key, q ^ v);
    return key;
  }
};

std::vector<Table> span(const std::vector<Table> &rows) {
  std::vector<Table> all(1);
  for (const auto &row : rows)
    for (unsigned i = 0, n = all.size(); i < n; ++i)
      all.push_back(all[i] ^ row);
  return all;
}

std::set<std::pair<int, Table>> fourth(const Space &s) {
  const auto nonlinear = span(s.gates);
  std::vector<Table> old;
  for (auto f : nonlinear)
    for (int i = 0; i < 64; ++i)
      old.push_back(f ^ linear[i]);
  const Quad fresh_blade = split(linear[64] & linear[128]).quadratic;
  std::set<std::pair<int, Table>> result;
  auto collect = [&](int used, Table f) {
    auto p = s.reduce(split(f));
    p.quadratic = s.coset(p.quadratic);
    if (!p.high && !p.quadratic)
      return;
    if (s.old_high.size() + bool(p.high) < 2)
      return;
    if (used == 6) {
      if (p.high)
        return;
      bool can_finish = false;
      for (auto q : s.old_low)
        can_finish |= nonsingular(p.quadratic ^ q ^ fresh_blade);
      if (!can_finish)
        return;
    }
    result.emplace(used, truth(p));
  };
  if (s.old_high.size() >= 2)
    for (unsigned i = 1; i < old.size(); ++i)
      for (unsigned j = i + 1; j < old.size(); ++j)
        collect(6, old[i] & old[j]);
  for (auto g : nonlinear) {
    for (auto f : old)
      collect(7, (linear[64] ^ g) & f);
    for (auto f : nonlinear)
      collect(8, (linear[64] ^ g) & (linear[128] ^ f));
  }
  return result;
}

// Enumerate the dependent prefixes with raw pairs, without a factor-plane
// quotient. The chosen ledgers retain the coordinate dimension separately
// because unused input factors remain available for later gates.
std::set<std::pair<int, Table>> extend(const Space &s, int prior, int stage) {
  const int bound = 1 << prior;
  const auto nonlinear = span(s.gates);
  std::vector<Table> old;
  for (auto f : nonlinear)
    for (int a = 0; a < bound; ++a)
      old.push_back(f ^ linear[a]);
  const Quad fresh_blade = split(linear[64] & linear[128]).quadratic;
  std::set<std::pair<int, Table>> result;
  auto collect = [&](int used, Table f) {
    if ((stage == 3 && (used < 4 || used >= 6)) || (stage == 4 && used < 6))
      return;
    auto p = s.reduce(split(f));
    p.quadratic = s.coset(p.quadratic);
    if (!p.high && !p.quadratic)
      return;
    if (stage == 3 && s.old_high.empty() && !p.high)
      return;
    if (stage == 4 && s.old_high.size() + bool(p.high) < 2)
      return;
    if (stage == 4 && used == 6) {
      bool can_finish = false;
      for (auto q : s.old_low) {
        can_finish |= nonsingular(q ^ fresh_blade);
        if (!p.high)
          can_finish |= nonsingular(p.quadratic ^ q ^ fresh_blade);
      }
      if (!can_finish)
        return;
    }
    result.emplace(used, mobius(truth(p)));
  };
  if (stage < 4 || prior >= 6)
    for (unsigned i = 1; i < old.size(); ++i)
      for (unsigned j = i + 1; j < old.size(); ++j)
        collect(prior, old[i] & old[j]);
  if (stage < 4 || prior >= 5)
    for (auto g : nonlinear)
      for (auto f : old)
        collect(prior + 1, (linear[bound] ^ g) & f);
  for (auto g : nonlinear)
    for (auto f : nonlinear)
      collect(prior + 2, (linear[bound] ^ g) & (linear[2 * bound] ^ f));
  return result;
}

struct Column {
  Compact high;
  Quad low;
  void operator^=(const Column &other) {
    high ^= other.high;
    low ^= other.low;
  }
};

int highest(Compact value) {
  uint64_t hi = value >> 64;
  return hi ? 127 - std::countl_zero(hi)
            : 63 - std::countl_zero(uint64_t(value));
}

// For each raw left factor, solve the linear kernel in the right factor.
// The Gray traversal updates columns by basis-pair products. Reduction
// follows actual wire-space quotients before the compact representation.
template <typename Visit> bool pure_returns(const Space &s, Visit visit) {
  std::vector<Table> wires;
  for (int i = 0; i < 8; ++i)
    wires.push_back(linear[1 << i]);
  wires.insert(wires.end(), s.gates.begin(), s.gates.end());
  const unsigned n = wires.size();
  if (n > 13)
    throw std::logic_error("too many wires");
  std::array<std::array<Column, 13>, 13> pair_column{};
  std::map<int, std::pair<Table, Compact>, std::greater<>> compact_basis;
  for (unsigned i = 0; i < n; ++i) {
    for (unsigned j = 0; j <= i; ++j) {
      auto p = s.reduce(split(wires[i] & wires[j]));
      Column c{0, p.quadratic};
      for (const auto &[pivot, row] : compact_basis) {
        if (!p.high.get(pivot))
          continue;
        p.high ^= row.first;
        c.high ^= row.second;
      }
      if (p.high) {
        if (compact_basis.size() >= 128)
          throw std::logic_error("compact overflow");
        const auto bit = Compact(1) << compact_basis.size();
        compact_basis.emplace(p.high.pivot(), std::pair{p.high, bit});
        c.high ^= bit;
      }
      pair_column[i][j] = pair_column[j][i] = c;
    }
  }
  std::array<Column, 13> products{};
  for (unsigned left = 1; left < (1U << n); ++left) {
    unsigned flip = std::countr_zero(left);
    std::array<Column, 128> basis;
    Compact pivots = 0;
    std::array<Quad, 13> kernel;
    unsigned dim = 0;
    for (unsigned j = 0; j < n; ++j) {
      products[j] ^= pair_column[flip][j];
      auto c = products[j];
      while (c.high) {
        int p = highest(c.high);
        const auto bit = Compact(1) << p;
        if (pivots & bit)
          c ^= basis[p];
        else {
          basis[p] = c;
          pivots |= bit;
          break;
        }
      }
      if (!c.high) {
        auto low = s.coset(c.low);
        if (low)
          kernel[dim++] = low;
      }
    }
    if (dim == 0)
      continue;
    std::array<Quad, 8192> all;
    all[0] = 0;
    unsigned size = 1;
    for (unsigned i = 0; i < dim; ++i) {
      for (unsigned j = 0; j < size; ++j) {
        auto q = all[j] ^ kernel[i];
        all[size + j] = q;
        if (q && visit(q))
          return true;
      }
      size *= 2;
    }
  }
  return false;
}

std::set<Quad> fifth(const Space &s, int used) {
  std::unordered_set<Quad> seen;
  std::set<Quad> result;
  auto visit = [&](Quad q) {
    auto r = s.coset(q);
    if (r && seen.insert(r).second)
      for (auto v : s.old_low)
        if (nonsingular(r ^ v))
          result.insert(r ^ v);
    return false;
  };
  if (used == 6)
    visit(split(linear[64] & linear[128]).quadratic);
  if (used == 7) {
    const auto nonlinear = span(s.gates);
    for (unsigned ell = 1; ell < 128; ++ell) {
      for (auto f : nonlinear) {
        auto p = s.reduce(split((linear[128] ^ f) & linear[ell]));
        if (!p.high)
          visit(p.quadratic);
      }
    }
  }
  if (used == 8)
    pure_returns(s, visit);
  return result;
}

bool sixth(const Space &s, Quad target) {
  std::unordered_set<Quad> seen;
  return pure_returns(s, [&](Quad q) {
    auto r = s.coset(q);
    if (!r || !seen.insert(r).second)
      return false;
    for (auto v : s.old_low)
      if (nonsingular(r ^ v) && nonsingular(r ^ v ^ target))
        return true;
    return false;
  });
}

void init() {
  unsigned k = 0;
  for (int i = 0; i < 8; ++i)
    for (int j = i + 1; j < 8; ++j)
      pairs[k++] = {i, j};
  for (unsigned x = 0; x < 256; ++x) {
    for (unsigned m = 0; m < 256; ++m)
      if (std::popcount(x & m) & 1)
        linear[m].set(x);
    if (std::popcount(x) > 2)
      high_mask.set(x);
  }
  for (unsigned a = 0; a < 256; ++a) {
    Table unit;
    unit.set(a);
    auto p = mobius(unit);
    for (unsigned monomial = 0; monomial < 256; ++monomial)
      if (p.get(monomial) != ((monomial & a) == a))
        throw std::logic_error("Moebius mismatch");
  }
  Table a, b;
  for (int i = 0; i < 4; ++i)
    a ^= linear[1 << i] & linear[16 << i];
  const unsigned row[] = {32, 48, 128, 192};
  for (int i = 0; i < 4; ++i)
    b ^= linear[1 << i] & linear[row[i]];
  auto q = split(a).quadratic, r = split(b).quadratic;
  auto costless_b = b ^ (linear[1] & linear[32]);
  if (!nonsingular(q) || !nonsingular(r) || !nonsingular(q ^ r) ||
      !sixth(Space({a, costless_b}), q))
    throw std::logic_error("positive control missed");
}

int dependent(int from, int to) {
  auto g1 = linear[1] & linear[2];
  auto seconds = extend(Space({g1}), 2, 2);
  int all_thirds = 0, selected = 0;
  uint64_t total4 = 0, total5 = 0;
  std::map<std::pair<int, int>, int> counts;
  for (const auto &[dim2, anf2] : seconds) {
    auto g2 = mobius(anf2);
    for (const auto &[dim3, anf3] : extend(Space({g1, g2}), dim2, 3)) {
      counts[{dim2, dim3}]++;
      int id = all_thirds++;
      if (id < from || id >= to)
        continue;
      ++selected;
      auto g3 = mobius(anf3);
      auto fourths = extend(Space({g1, g2, g3}), dim3, 4);
      total4 += fourths.size();
      uint64_t local5 = 0;
      for (const auto &[dim4, anf4] : fourths) {
        auto g4 = mobius(anf4);
        auto targets = fifth(Space({g1, g2, g3, g4}), dim4);
        local5 += targets.size();
        for (auto target : targets) {
          auto g5 = truth({{}, target});
          if (sixth(Space({g1, g2, g3, g4, g5}), target)) {
            std::cerr << "Sixth gain in dependent prefix " << id
                      << ", fifth target " << target << '\n';
            return 1;
          }
        }
      }
      total5 += local5;
      if (local5 || id % 100 == 0)
        std::cout << id << " dims " << dim2 << ' ' << dim3 << " fourth "
                  << fourths.size() << " fifth " << local5 << " sixth 0"
                  << std::endl;
    }
  }
  for (auto [dims, n] : counts)
    std::cout << "Dimensions " << dims.first << ' ' << dims.second << ": " << n
              << '\n';
  std::cout << "SUM " << all_thirds << ' ' << selected << ' ' << total4 << ' '
            << total5 << " 0" << std::endl;
  return all_thirds == 2697 ? 0 : 1;
}

int main(int argc, char **argv) {
  init();
  if (argc < 2)
    return 2;
  if (std::string_view(argv[1]) == "--dependent") {
    if (argc != 4)
      return 2;
    return dependent(std::atoi(argv[2]), std::atoi(argv[3]));
  }
  for (int arg = 1; arg < argc; ++arg) {
    int id = std::atoi(argv[arg]);
    if (id < 1 || id > 63)
      return 2;
    auto g1 = linear[1] & linear[2];
    auto g2 = (linear[4] ^ ((id & 32) ? g1 : Table{})) &
              (linear[8] ^ ((id & 16) ? g1 : Table{}));
    auto t = span({g1, g2});
    auto g3 = (linear[16] ^ t[(id / 4) & 3]) & (linear[32] ^ t[id & 3]);
    auto states = fourth(Space({g1, g2, g3}));
    uint64_t count5 = 0;
    for (const auto &[used, g4] : states) {
      auto targets = fifth(Space({g1, g2, g3, g4}), used);
      count5 += targets.size();
      for (auto target : targets) {
        auto g5 = truth({{}, target});
        if (sixth(Space({g1, g2, g3, g4, g5}), target)) {
          std::cerr << "Sixth target gain in prefix " << id << '\n';
          return 1;
        }
      }
    }
    std::cout << id << " fourth " << states.size() << " fifth " << count5
              << " sixth 0" << std::endl;
  }
}
