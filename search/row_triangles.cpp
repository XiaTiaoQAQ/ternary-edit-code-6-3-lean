#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using Index = uint32_t;
using Key12 = std::array<uint8_t, 12>;

// Direct deletion-shadow criterion, independent of the dynamic program in the edge generator.
struct Compatible {
    std::array<std::array<uint64_t, 4>, 243> after{};
    std::array<uint8_t, 243> plus{};
    Compatible() {
        std::array<std::array<int, 6>, 486> words{}, delta{};
        for (int w = 0; w < 486; w++) {
            int x = w;
            for (int j = 5; j >= 0; --j) {
                words[w][j] = x % 3;
                x /= 3;
            }
            for (int t = 0; t < 6; t++)
                for (int j = 0; j < 6; j++)
                    if (t != j)
                        delta[w][t] = 3 * delta[w][t] + words[w][j];
        }
        for (int u = 0; u < 243; u++) {
            int rot = 0;
            for (int j = 1; j < 6; j++)
                rot = 3 * rot + (words[u][j] + 1) % 3;
            plus[u] = rot;
            for (int v = 0; v < 243; v++) {
                int d = 0;
                for (int j = 0; j < 6; j++)
                    d += words[u][j] != words[243 + v][j];
                if (d < 3)
                    continue;
                bool hit = false;
                for (int x : delta[u])
                    for (int y : delta[243 + v])
                        if (x == y)
                            hit = true;
                if (!hit)
                    after[u][v >> 6] |= uint64_t(1) << (v & 63);
            }
        }
    }
};
// For A -> B, every common member of out(B) and in(A) closes one rooted walk A -> B -> C -> A.
uint64_t shared_neighbors(const std::vector<Index> &out, uint64_t i, uint64_t end,
                          const std::vector<Index> &in, uint64_t j, uint64_t stop) {
    uint64_t matches = 0;
    while (i < end && j < stop) {
        if (out[i] == in[j]) {
            ++matches;
            ++i;
            ++j;
        } else if (out[i] < in[j])
            ++i;
        else
            ++j;
    }
    return matches;
}
uint64_t closed_at(Index a, const std::vector<uint64_t> &offsets, const std::vector<Index> &edges,
                   const std::vector<uint64_t> &incomingOffsets, const std::vector<Index> &incoming) {
    const auto low = incomingOffsets[a], stop = incomingOffsets[a + 1];
    if (low == stop)
        return 0;
    uint64_t count = 0;
    for (uint64_t t = offsets[a]; t < offsets[a + 1]; ++t) {
        const Index b = edges[t];
        count += shared_neighbors(edges, offsets[b], offsets[b + 1], incoming, low, stop);
    }
    return count;
}

// Keep eleven words in each leading class of the published witness, giving a real three-row cycle.
void positive_code(const std::filesystem::path &file) {
    std::vector<std::vector<Index>> row(3);
    std::ifstream stream(file);
    std::string word;
    while (stream >> word) {
        if (word.size() != 6 || word.find_first_not_of("012") != std::string::npos)
            throw std::runtime_error("invalid ternary word in witness");
        const int a = word[0] - '0';
        if (row[a].size() == 11)
            continue;
        Index suffix = 0;
        for (size_t j = 1; j < word.size(); ++j)
            suffix = 3 * suffix + (word[j] - '0' + 3 - a) % 3;
        row[a].push_back(suffix);
    }
    for (const auto &r : row)
        if (r.size() != 11)
            throw std::runtime_error("the witness needs eleven words per row");
    Compatible graph;
    auto edge = [&](Index a, Index b) {
        for (Index u : row[a])
            for (Index v : row[b]) {
                const auto y = graph.plus[v];
                if (((graph.after[u][y >> 6] >> (y & 63)) & 1) == 0)
                    return false;
            }
        return true;
    };
    std::vector<uint64_t> out_start{0}, in_start{0};
    std::vector<Index> out, in;
    for (Index a = 0; a < 3; ++a) {
        for (Index b = 0; b < 3; ++b) {
            if (edge(a, b))
                out.push_back(b);
            if (edge(b, a))
                in.push_back(b);
        }
        out_start.push_back(out.size());
        in_start.push_back(in.size());
    }
    uint64_t closed = 0;
    for (Index a = 0; a < 3; ++a)
        closed += closed_at(a, out_start, out, in_start, in);
    if (!edge(0, 1) || !edge(1, 2) || !edge(2, 0) || closed < 3)
        throw std::runtime_error("the known code's cycle was missed");
    std::cout << "positive_33_word_closed_walks " << closed << std::endl;
}
void check_intersections() {
    const std::vector<Index> a{0, 1, 3, 7, 8}, b{1, 2, 3, 7, 9};
    if (shared_neighbors(a, 0, 5, b, 0, 5) != 3 || shared_neighbors(a, 0, 1, b, 1, 3) != 0 ||
        shared_neighbors(a, 2, 4, b, 1, 4) != 2 || shared_neighbors(a, 0, 0, b, 0, 0) != 0)
        throw std::logic_error("neighbor-intersection test failed");
}
int main(int argc, char **argv) {
    check_intersections();
    if (argc == 2 && std::string(argv[1]) == "--self-test") {
        std::cout << "intersection tests passed\n";
        return 0;
    }
    if (argc == 3 && std::string(argv[1]) == "--positive") {
        positive_code(argv[2]);
        return 0;
    }
    if (argc != 5)
        throw std::runtime_error("catalog directory shardSize workers");
    const Index n = 45325712, step = std::stoul(argv[3]);
    std::filesystem::path dir = argv[2];
    int workers = std::stoi(argv[4]);
    if (step == 0 || workers < 1)
        throw std::runtime_error("shard size and worker count must be positive");
    std::vector<Key12> codes(n);
    std::ifstream source(argv[1], std::ios::binary);
    char extra;
    if (!source.read((char *)codes.data(), 12ULL * n) || source.get(extra))
        throw std::runtime_error("source catalog size");
    for (const auto &code : codes)
        for (uint8_t x : code)
            if (x >= 243)
                throw std::runtime_error("word index out of range");
    std::vector<uint64_t> offsets(n + 1, 0), incomingOffsets(n + 1, 0);
    uint64_t bytes = 0;
    auto filename = [&](Index a, Index b) {
        return dir / ("row-" + std::to_string(a) + "-" + std::to_string(b) + ".bin");
    };
    for (Index start = 0; start < n; start += step)
        bytes += std::filesystem::file_size(filename(start, std::min(n, start + step)));
    if (bytes % 4 || bytes / 4 < n)
        throw std::runtime_error("shard size");
    std::vector<Index> edges(bytes / 4 - n);
    uint64_t m = 0;
    Index nonempty = 0, maxout = 0;
    Compatible ok;
    for (Index start = 0; start < n; start += step) {
        const Index end = std::min(n, start + step);
        std::ifstream f(filename(start, end), std::ios::binary);
        for (Index i = start; i < end; i++) {
            Index count = 0;
            if (!f.read((char *)&count, 4) || m + count > edges.size())
                throw std::runtime_error("corrupt degree");
            if (count && !f.read((char *)(edges.data() + m), 4ULL * count))
                throw std::runtime_error("short edge list");
            nonempty += count != 0;
            maxout = std::max(maxout, count);
            std::array<uint64_t, 4> p = ok.after[codes[i][0]];
            for (int k = 1; k < 12; k++)
                for (int b = 0; b < 4; b++)
                    p[b] &= ok.after[codes[i][k]][b];
            for (uint64_t k = m; k < m + count; k++) {
                Index j = edges[k];
                if (j >= n || (k > m && edges[k - 1] >= j))
                    throw std::runtime_error("duplicate or unordered edge");
                for (uint8_t x : codes[j]) {
                    uint8_t y = ok.plus[x];
                    if (!((p[y >> 6] >> (y & 63)) & 1))
                        throw std::runtime_error("invalid edge");
                }
                ++incomingOffsets[j + 1];
            }
            m += count;
            offsets[i + 1] = m;
        }
        if (f.get(extra))
            throw std::runtime_error("trailing data");
    }
    if (m != edges.size())
        throw std::runtime_error("wrong total");
    for (Index i = 0; i < n; i++)
        incomingOffsets[i + 1] += incomingOffsets[i];
    std::vector<Index> incoming(m);
    {
        auto next = incomingOffsets;
        for (Index i = 0; i < n; i++)
            for (uint64_t p = offsets[i]; p < offsets[i + 1]; p++)
                incoming[next[edges[p]]++] = i;
    }
    std::atomic<Index> chunk{0};
    std::atomic<uint64_t> closed{0};
    std::vector<std::thread> pool;
    for (int h = 0; h < workers; h++)
        pool.emplace_back([&] {
            uint64_t local = 0;
            for (Index first; (first = chunk.fetch_add(8192)) < n;) {
                Index end = std::min(n, Index(first + 8192));
                for (Index a = first; a < end; ++a)
                    local += closed_at(a, offsets, edges, incomingOffsets, incoming);
            }
            closed.fetch_add(local);
        });
    for (auto &t : pool)
        t.join();
    std::cout << "vertices " << n << " directed_edges " << m << " positive_outdegree " << nonempty
              << " max_outdegree " << maxout << " closed_walks_length_three " << closed.load() << std::endl;
}
