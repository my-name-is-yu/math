// Check whether a 17-element subset extends two intersecting allowed zero-sum
// quadruples. The input catalogue and the orbit representatives are certified
// separately. Missing or invalid evidence is an error. There is no node budget.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Mask = __uint128_t;
using Word = std::uint64_t;

Mask flag(unsigned x) { return Mask{1} << x; }
unsigned count(Mask x) {
    return std::popcount(Word(x)) + std::popcount(Word(x >> 64));
}
unsigned highest(Mask x) {
    return Word(x >> 64) ? 63 + std::bit_width(Word(x >> 64)) : std::bit_width(Word(x))-1;
}

struct Catalogue {
    // A triple of distinct chosen vertices determines the fourth as their XOR.
    // A zero entry is harmless because vertex zero is excluded from the start.
    std::array<std::array<std::array<unsigned char,128>,128>,128> fourth{};
    std::array<std::array<unsigned char,128>,128> third{};
    std::vector<Mask> quadruples;
    std::vector<unsigned> roots;

    Catalogue() {
        for (unsigned x=0; x<128; ++x)
            for (unsigned y=0; y<128; ++y) {
                third[x][y] = x^y;
                for (unsigned z=0; z<128; ++z) fourth[x][y][z] = x^y^z;
            }
        unsigned triples, quads, orbits;
        if (!(std::cin >> triples >> quads >> orbits) || triples!=1 || quads!=1004 || orbits!=187)
            throw std::runtime_error("incorrect geometry header");
        for (unsigned size : {3u,4u}) {
            for (unsigned j=0; j<(size==3 ? triples : quads); ++j) {
                std::vector<unsigned> points(size);
                unsigned sum=0;
                Mask support=0;
                for (auto& x : points) {
                    if (!(std::cin >> x) || x==0 || x>=128 || x==1 || x==64 || x==127)
                        throw std::runtime_error("invalid free form");
                    sum ^= x;
                    support |= flag(x);
                }
                if (sum || count(support)!=size) throw std::runtime_error("invalid addition circuit");
                if (size==4) quadruples.push_back(support);
                for (unsigned x : points)
                    for (unsigned y : points) if (x!=y) {
                        if (size==3) third[x][y]=0;
                        else for (unsigned z : points)
                            if (z!=x && z!=y) fourth[x][y][z]=0;
                    }
            }
        }
        for (unsigned i=0; i<orbits; ++i) {
            unsigned root;
            if (!(std::cin >> root) || root >= quadruples.size())
                throw std::runtime_error("invalid orbit representative");
            roots.push_back(root);
        }
        std::string trailing;
        if (std::cin >> trailing) throw std::runtime_error("trailing input");
    }
};

struct Checker {
    const Catalogue& catalogue;
    std::array<unsigned,17> selected{};
    Word nodes=0, seeds=0;
    static constexpr Mask free_forms = ~(Mask{1} | (Mask{1}<<1) | (Mask{1}<<64) | (Mask{1}<<127));

    // Return all candidates still compatible after appending x. Every newly
    // forbidden triple or quadruple includes x and one or two earlier forms.
    Mask append(unsigned depth, unsigned x, Mask available) {
        Mask forbidden=flag(x);
        for (unsigned i=0; i<depth; ++i) {
            const unsigned a=selected[i];
            forbidden |= flag(catalogue.third[x][a]);
            const auto& row=catalogue.fourth[x][a];
            for (unsigned j=0; j<i; ++j) forbidden |= flag(row[selected[j]]);
        }
        selected[depth]=x;
        return available & ~forbidden;
    }

    void extend(unsigned depth, Mask available) {
        ++nodes;
        if (depth==17) throw std::runtime_error("found admissible 17-set");
        while (depth+count(available)>=17) {
            unsigned x=highest(available);
            available ^= flag(x);
            Mask next=append(depth,x,available);
            if (depth+1+count(next)>=17) extend(depth+1,next);
        }
    }

    void run(unsigned root) {
        const Mask first=catalogue.quadruples.at(root);
        std::set<Mask> unions;
        for (Mask second : catalogue.quadruples)
            if (second!=first && (second & first)) unions.insert(first | second);
        for (Mask seed : unions) {
            Mask available=free_forms;
            unsigned depth=0;
            while (seed) {
                unsigned x=highest(seed);
                if (!(available & flag(x))) break;
                available=append(depth++,x,available);
                seed ^= flag(x);
            }
            if (!seed) {
                ++seeds;
                extend(depth,available);
            }
        }
    }
};

int main(int argc,char**argv) try {
    // Optional shard arguments partition the 187 certified representatives.
    // A complete certificate requires the default run or all shards.
    if (argc!=1 && argc!=3) throw std::runtime_error("usage: checker [begin end]");
    static Catalogue catalogue;
    unsigned begin=argc==3 ? std::stoul(argv[1]) : 0;
    unsigned end=argc==3 ? std::stoul(argv[2]) : catalogue.roots.size();
    if (begin>=end || end>catalogue.roots.size()) throw std::runtime_error("invalid shard");
    Checker check{catalogue};
    for (unsigned i=begin; i<end; ++i) check.run(catalogue.roots[i]);
    std::cout << "COMPLETE roots=[" << begin << ',' << end << ") seeds=" << check.seeds
              << " descending_nodes=" << check.nodes << " admissible_17_sets=0\n";
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
