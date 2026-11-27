// Vertices are size-twelve five-symbol codes. A -> B means that 0A and 1(B+1) are compatible.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using Key = std::array<uint8_t, 12>;
struct Mask {
    std::array<uint64_t, 4> b{};
    bool any() const { return (b[0] | b[1] | b[2] | b[3]) != 0; }
    int first() const {
        for (int i = 0; i < 4; i++)
            if (b[i])
                return 64 * i + __builtin_ctzll(b[i]);
        throw std::logic_error("zero");
    }
    void set(int v) { b[v >> 6] |= uint64_t(1) << (v & 63); }
    void erase(int v) { b[v >> 6] &= ~(uint64_t(1) << (v & 63)); }
    Mask meet(Mask r) const {
        for (int h = 0; h < 4; h++)
            r.b[h] &= b[h];
        return r;
    }
    void without(Mask r) {
        for (int h = 0; h < 4; h++)
            b[h] &= ~r.b[h];
    }
};
struct Graph {
    std::array<Mask, 243> inside, across;
    std::array<uint8_t, 243> rotate;
    Mask full;
    static std::array<int, 6> digits(int i) {
        std::array<int, 6> x{};
        for (int j = 5; j >= 0; --j) {
            x[j] = i % 3;
            i /= 3;
        }
        return x;
    }
    static int distance(int v, int u) {
        auto a = digits(v), b = digits(u);
        int p[7] = {0, 1, 2, 3, 4, 5, 6}, q[7]{};
        for (int i = 1; i <= 6; i++) {
            q[0] = i;
            for (int j = 1; j <= 6; j++)
                q[j] = std::min({p[j] + 1, q[j - 1] + 1, p[j - 1] + (a[i - 1] != b[j - 1])});
            std::copy(q, q + 7, p);
        }
        return p[6];
    }
    Graph() {
        for (int v = 0; v < 243; v++) {
            full.set(v);
            int z = v, r = 0, k = 1;
            for (int j = 0; j < 5; j++, k *= 3) {
                r += k * ((z % 3 + 2) % 3);
                z /= 3;
            }
            rotate[v] = r;
            for (int u = 0; u < 243; u++) {
                if (distance(v, u) >= 3)
                    inside[v].set(u);
                if (distance(v, 243 + u) >= 3)
                    across[v].set(u);
            }
        }
    }
};
struct Rows {
    std::vector<Key> keys;
    std::vector<uint32_t> slots;
    uint64_t hash(const Key &key) const {
        uint64_t a;
        uint32_t b;
        std::memcpy(&a, key.data(), 8);
        std::memcpy(&b, key.data() + 8, 4);
        a ^= uint64_t(b) * 0x9e3779b97f4a7c15ULL;
        a ^= a >> 29;
        a *= 0xbf58476d1ce4e5b9ULL;
        a ^= a >> 32;
        return a;
    }
    explicit Rows(const std::filesystem::path &path) {
        auto bytes = std::filesystem::file_size(path);
        if (bytes != uint64_t(45325712) * 12)
            throw std::runtime_error("unexpected row catalogue size");
        keys.resize(bytes / 12);
        std::ifstream in(path, std::ios::binary);
        if (!in.read(reinterpret_cast<char *>(keys.data()), bytes))
            throw std::runtime_error("catalog read");
        size_t cap = 1;
        while (cap < keys.size() * 3 / 2)
            cap *= 2;
        slots.assign(cap, UINT32_MAX);
        for (uint32_t i = 0; i < keys.size(); i++) {
            auto &k = keys[i];
            std::sort(k.begin(), k.end());
            if (k.back() >= 243 || std::adjacent_find(k.begin(), k.end()) != k.end())
                throw std::runtime_error("invalid row");
            size_t j = hash(k) & (cap - 1);
            while (slots[j] != UINT32_MAX) {
                if (keys[slots[j]] == k)
                    throw std::runtime_error("duplicate catalogue entry");
                j = (j + 1) & (cap - 1);
            }
            slots[j] = i;
        }
    }
    uint32_t index(Key k) const {
        std::sort(k.begin(), k.end());
        auto n = slots.size();
        size_t j = hash(k) & (n - 1);
        while (slots[j] != UINT32_MAX) {
            if (keys[slots[j]] == k)
                return slots[j];
            j = (j + 1) & (n - 1);
        }
        throw std::runtime_error("complete five-word catalogue missed an endpoint");
    }
};
struct Search {
    const Graph &g;
    const Rows &rows;
    std::array<uint8_t, 12> path{};
    std::vector<uint32_t> hits;
    uint64_t nodes = 0;
    void enumerate(Mask p, int k) {
        ++nodes;
        if (k == 12) {
            hits.push_back(rows.index(path));
            return;
        }
        if (k == 11) {
            while (p.any()) {
                int v = p.first();
                p.erase(v);
                path[k] = g.rotate[v];
                hits.push_back(rows.index(path));
            }
            return;
        }
        // Greedily color the compatibility graph; one clique uses at most one vertex of each color.
        uint8_t order[243], level[243];
        int length = 0, n = 0;
        Mask uncolored = p;
        while (uncolored.any()) {
            ++n;
            Mask q = uncolored;
            while (q.any()) {
                int v = q.first();
                q.erase(v);
                uncolored.erase(v);
                q.without(g.inside[v]);
                order[length] = v;
                level[length++] = n;
            }
        }
        for (int j = length - 1; j >= 0 && k + level[j] >= 12; --j) {
            int v = order[j];
            p.erase(v);
            path[k] = g.rotate[v];
            enumerate(p.meet(g.inside[v]), k + 1);
        }
    }
    const std::vector<uint32_t> &neighbors(uint32_t idx) {
        Mask p = g.full;
        for (auto v : rows.keys[idx])
            p = p.meet(g.across[v]);
        hits.clear();
        enumerate(p, 0);
        std::sort(hits.begin(), hits.end());
        if (std::adjacent_find(hits.begin(), hits.end()) != hits.end())
            throw std::logic_error("duplicate edge");
        return hits;
    }
};
int main(int argc, char **argv) {
    if (argc != 7) {
        std::cerr << "catalog outdir start end shardSize workers\n";
        return 2;
    }
    Graph g;
    Rows rows(argv[1]);
    std::filesystem::path dir = argv[2];
    std::filesystem::create_directories(dir);
    uint32_t begin = std::stoul(argv[3]), end = std::stoul(argv[4]), step = std::stoul(argv[5]);
    int workers = std::stoi(argv[6]);
    if (begin > end || end > rows.keys.size() || !step || workers < 1)
        throw std::runtime_error("range");
    std::atomic<uint32_t> pos{begin};
    std::mutex m;
    std::vector<std::thread> threads;
    for (int h = 0; h < workers; h++)
        threads.emplace_back([&] {
            Search work{g, rows};
            uint32_t start;
            while ((start = pos.fetch_add(step)) < end) {
                uint32_t stop = std::min(end, start + step);
                auto target = dir / ("row-" + std::to_string(start) + "-" + std::to_string(stop) + ".bin");
                auto tmp = target;
                tmp += ".part";
                if (std::filesystem::exists(target))
                    continue;
                std::ofstream o(tmp, std::ios::binary);
                if (!o)
                    throw std::runtime_error("cannot write adjacency shard");
                uint64_t edges = 0;
                uint32_t nonempty = 0, largest = 0;
                work.nodes = 0;
                auto tm = std::chrono::steady_clock::now();
                for (uint32_t i = start; i < stop; i++) {
                    auto const &ns = work.neighbors(i);
                    uint32_t n = ns.size();
                    o.write(reinterpret_cast<char *>(&n), 4);
                    o.write(reinterpret_cast<const char *>(ns.data()), 4 * n);
                    edges += n;
                    nonempty += (n != 0);
                    largest = std::max(largest, n);
                }
                o.close();
                if (!o)
                    throw std::runtime_error("shard write");
                std::filesystem::rename(tmp, target);
                auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - tm).count();
                std::lock_guard<std::mutex> lock(m);
                std::cout << start << " " << stop << " edges " << edges << " nonempty " << nonempty << " max "
                          << largest << " nodes " << work.nodes << " elapsed " << elapsed << std::endl;
            }
        });
    for (auto &t : threads)
        t.join();
}
