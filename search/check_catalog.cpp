#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = __uint128_t;
constexpr Mask ALL = (Mask(1) << 81) - 1;
int pop(Mask m) {
    return __builtin_popcountll(static_cast<std::uint64_t>(m)) +
           __builtin_popcountll(static_cast<std::uint64_t>(m >> 64));
}
int fst(Mask m) {
    auto left = static_cast<std::uint64_t>(m);
    return left ? __builtin_ctzll(left) : 64 + __builtin_ctzll(static_cast<std::uint64_t>(m >> 64));
}
// Partition by the middle coordinate; the order within each group is lexical.
struct Graph {
    std::array<std::array<int, 81>, 3> word{};
    std::array<std::array<std::array<Mask, 3>, 81>, 3> compatible{};
    Graph() {
        std::array<std::array<int, 5>, 243> ds{}, deletions{};
        std::array<int, 3> sizes{};
        for (int w = 0; w < 243; ++w) {
            int z = w;
            for (int i = 4; i >= 0; --i) {
                ds[w][i] = z % 3;
                z /= 3;
            }
            int g = ds[w][2];
            word[g][sizes[g]++] = w;
            for (int omit = 0; omit < 5; ++omit) {
                int a = 0;
                for (int j = 0; j < 5; ++j)
                    if (j != omit)
                        a = 3 * a + ds[w][j];
                deletions[w][omit] = a;
            }
        }
        for (int a = 0; a < 3; ++a)
            for (int i = 0; i < 81; ++i)
                for (int b = 0; b < 3; ++b)
                    for (int j = 0; j < 81; ++j) {
                        int u = word[a][i], v = word[b][j], h = 0;
                        for (int k = 0; k < 5; ++k)
                            h += ds[u][k] != ds[v][k];
                        if (h < 3)
                            continue;
                        bool ok = true;
                        for (int x : deletions[u])
                            for (int y : deletions[v])
                                if (x == y)
                                    ok = false;
                        if (ok)
                            compatible[a][i][b] |= Mask(1) << j;
                    }
    }
};

template <int K> struct Check {
    using Record = std::array<unsigned char, K>;
    const Graph graph;
    std::vector<Record> reference, second;
    std::array<int, 3> labels{};
    std::array<Mask, 3> selected{};
    std::array<int, 3> quotas{};
    std::uint64_t enumerated = 0;

    explicit Check(const char *file) {
        std::ifstream in(file, std::ios::binary | std::ios::ate);
        if (!in)
            throw std::runtime_error("missing reference");
        auto size = in.tellg();
        if (size % K)
            throw std::runtime_error("truncated reference");
        reference.resize(size / K);
        in.seekg(0);
        if (!in.read(reinterpret_cast<char *>(reference.data()), size))
            throw std::runtime_error("read failed");
        second.reserve(reference.size());
    }
    void emit() {
        Record r{};
        int n = 0;
        for (int g = 0; g < 3; ++g)
            for (Mask s = selected[g]; s; s &= s - 1)
                r[n++] = graph.word[g][fst(s)];
        if (n != K)
            throw std::runtime_error("wrong record size");
        std::sort(r.begin(), r.end());
        second.push_back(r);
        ++enumerated;
    }
    // Build the three class subsets directly. Each word can be selected at most
    // once in increasing order. After selecting a word intersect every pool.
    void walk(int level, int need, std::array<Mask, 3> pools) {
        int g = labels[level];
        if (need == 0) {
            if (level == 2)
                emit();
            else
                walk(level + 1, quotas[labels[level + 1]], pools);
            return;
        }
        Mask &available = pools[g];
        while (pop(available) >= need) {
            int v = fst(available);
            Mask bit = Mask(1) << v;
            available ^= bit;
            auto smaller = pools;
            bool enough = true;
            const auto &neighbours = graph.compatible[g][v];
            for (int l = level; l < 3; ++l) {
                int h = labels[l];
                smaller[h] &= neighbours[h];
                if (pop(smaller[h]) < (h == g ? need - 1 : quotas[h])) {
                    enough = false;
                    break;
                }
            }
            if (!enough)
                continue;
            selected[g] |= bit;
            walk(level, need - 1, smaller);
            selected[g] ^= bit;
        }
    }
    void run() {
        // A length-five Hamming-distance-three code with a fixed coordinate
        // projects injectively onto any two of the other four coordinates.
        // There are nine such pairs of symbols, hence a class has size at most 9.
        for (int a = 0; a <= 9; ++a)
            for (int b = 0; b <= 9; ++b) {
                int c = K - a - b;
                if (c < 0 || c > 9)
                    continue;
                quotas = {a, b, c};
                labels = {0, 1, 2};
                std::stable_sort(labels.begin(), labels.end(),
                                 [&](int x, int y) { return quotas[x] > quotas[y]; });
                walk(0, quotas[labels[0]], {ALL, ALL, ALL});
            }
        if (reference.size() != second.size())
            throw std::runtime_error("cardinalities differ");
        auto less = [](const Record &a, const Record &b) {
            return std::memcmp(a.data(), b.data(), K) < 0;
        };
        std::sort(reference.begin(), reference.end(), less);
        std::sort(second.begin(), second.end(), less);
        if (reference != second)
            throw std::runtime_error("sorted catalogs differ");
        if (std::adjacent_find(reference.begin(), reference.end()) != reference.end())
            throw std::runtime_error("repeated suffix code");
        std::cout << "size=" << K << " identical_distinct_records=" << enumerated << std::endl;
    }
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    switch (std::stoi(argv[1])) {
    case 12:
        Check<12>(argv[2]).run();
        break;
    case 13:
        Check<13>(argv[2]).run();
        break;
    case 14:
        Check<14>(argv[2]).run();
        break;
    case 15:
        Check<15>(argv[2]).run();
        break;
    case 16:
        Check<16>(argv[2]).run();
        break;
    default:
        return 2;
    }
}
