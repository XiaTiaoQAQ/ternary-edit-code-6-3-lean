// Complete a fixed first-symbol class with two unrestricted classes.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Wide = __uint128_t;
constexpr int symbols5 = 243;
constexpr int universe = 729;
using Graph = std::array<std::array<unsigned char, universe>, universe>;

int first(Wide bits) {
    auto low = static_cast<std::uint64_t>(bits);
    return low ? __builtin_ctzll(low)
               : 64 + __builtin_ctzll(static_cast<std::uint64_t>(bits >> 64));
}

Wide vertex_bit(int v) {
    return Wide(1) << v;
}
int count(Wide bits) {
    return __builtin_popcountll(static_cast<std::uint64_t>(bits)) +
           __builtin_popcountll(static_cast<std::uint64_t>(bits >> 64));
}

struct Side {
    std::vector<int> words;
    std::array<Wide, 128> adjacent{}, across{};
    Wide all() const {
        return words.empty() ? 0 : (~Wide(0) >> (128 - words.size()));
    }
};

struct Order {
    std::array<unsigned char, 128> vertices{}, bounds{};
    int length = 0, colors = 0;
};

// A color class is a set of mutually incompatible words; a code uses at most one.
Order coloring(const Side &side, Wide remaining) {
    Order out;
    while (remaining) {
        ++out.colors;
        Wide available = remaining;
        while (available) {
            int v = first(available);
            Wide bit = vertex_bit(v);
            out.vertices[out.length] = v;
            out.bounds[out.length++] = out.colors;
            remaining ^= bit;
            available &= ~bit & ~side.adjacent[v];
        }
    }
    return out;
}

struct Decision {
    Side groups[2];
    std::vector<int> chosen;
    std::uint64_t nodes = 0;

    bool solve(Wide left, int need_left, Wide right, int need_right) {
        ++nodes;
        if (need_left == 0 && need_right == 0)
            return true;
        if (count(left) < need_left || count(right) < need_right)
            return false;
        Order a = coloring(groups[0], need_left ? left : 0);
        if (a.colors < need_left)
            return false;
        Order b = coloring(groups[1], need_right ? right : 0);
        if (b.colors < need_right)
            return false;
        bool use_left = need_right == 0 ||
                        (need_left > 0 &&
                         (a.colors - need_left < b.colors - need_right ||
                          (a.colors - need_left == b.colors - need_right && a.length <= b.length)));
        const int side = use_left ? 0 : 1;
        const auto &order = use_left ? a : b;
        int required = use_left ? need_left : need_right;
        for (int i = order.length - 1; i >= 0 && order.bounds[i] >= required; --i) {
            int v = order.vertices[i];
            auto &vertices = use_left ? left : right;
            vertices ^= vertex_bit(v);
            const auto &group = groups[side];
            chosen.push_back(group.words[v]);
            bool found = use_left ? solve(left & group.adjacent[v], need_left - 1,
                                          right & group.across[v], need_right)
                                  : solve(left & group.across[v], need_left,
                                          right & group.adjacent[v], need_right - 1);
            if (found)
                return true;
            chosen.pop_back();
        }
        return false;
    }

    Decision(const Graph &compatible, const std::vector<int> &fixed) {
        for (int side = 0; side < 2; ++side) {
            auto &words = groups[side].words;
            int begin = (1 + side) * symbols5;
            for (int w = begin; w < begin + symbols5; ++w) {
                if (std::all_of(fixed.begin(), fixed.end(),
                                [&](int v) { return compatible[v][w]; }))
                    words.push_back(w);
            }
            if (words.size() > 128)
                throw std::runtime_error("too many candidates for bitset");
            std::array<int, universe> degree{};
            for (int w : words)
                for (int v : words)
                    degree[w] += compatible[w][v];
            std::sort(words.begin(), words.end(), [&](int u, int v) {
                return degree[u] != degree[v] ? degree[u] > degree[v] : u < v;
            });
        }
        for (int side = 0; side < 2; ++side) {
            auto &group = groups[side];
            const auto &other = groups[1 - side];
            for (int i = 0; i < static_cast<int>(group.words.size()); ++i) {
                int v = group.words[i];
                for (int j = 0; j < static_cast<int>(group.words.size()); ++j)
                    if (compatible[v][group.words[j]])
                        group.adjacent[i] |= vertex_bit(j);
                for (int j = 0; j < static_cast<int>(other.words.size()); ++j)
                    if (compatible[v][other.words[j]])
                        group.across[i] |= vertex_bit(j);
            }
        }
    }

    bool complete(int total) {
        Wide left = groups[0].all(), right = groups[1].all();
        int hi_left = std::min(total, coloring(groups[0], left).colors);
        int hi_right = std::min(total, coloring(groups[1], right).colors);
        while (hi_left > 0 && !solve(left, hi_left, 0, 0))
            --hi_left;
        chosen.clear();
        while (hi_right > 0 && !solve(0, 0, right, hi_right))
            --hi_right;
        chosen.clear();
        for (int k = std::max(0, total - hi_right); k <= hi_left; ++k)
            if (solve(left, k, right, total - k))
                return true;
        return false;
    }
};

std::string word(int index) {
    std::string result(6, '0');
    for (int j = 5; j >= 0; --j) {
        result[j] += index % 3;
        index /= 3;
    }
    return result;
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 6) {
        std::cerr
            << "Usage: prefix_search conflicts.graph suffixes.txt target [shard shard_count]\n";
        return 2;
    }
    static Graph compatible;
    std::ifstream edges(argv[1]), codes(argv[2]);
    if (!edges || !codes)
        throw std::runtime_error("missing input");
    std::string line;
    std::getline(edges, line);
    if (line != "729 33834")
        throw std::runtime_error("unexpected graph header");
    for (int i = 0; i < universe; ++i) {
        compatible[i].fill(1);
        compatible[i][i] = 0;
        if (!std::getline(edges, line))
            throw std::runtime_error("short graph");
        std::istringstream row(line);
        for (int j; row >> j;)
            compatible[i].at(j - 1) = 0;
    }
    int target = std::stoi(argv[3]);
    int shard = argc >= 5 ? std::stoi(argv[4]) : 0;
    int total_shards = argc >= 6 ? std::stoi(argv[5]) : 1;
    if (target < 1 || target > 729 || total_shards < 1 || shard < 0 || shard >= total_shards)
        throw std::runtime_error("invalid target or shard");
    int index = 0, checked = 0;
    std::uint64_t nodes = 0;
    auto start = std::chrono::steady_clock::now();
    while (std::getline(codes, line)) {
        if (index++ % total_shards != shard)
            continue;
        std::istringstream row(line);
        std::vector<int> fixed;
        for (int v; row >> v;) {
            if (v < 0 || v >= symbols5)
                throw std::runtime_error("suffix out of range");
            for (int w : fixed)
                if (!compatible[v][w])
                    throw std::runtime_error("incompatible prefix");
            fixed.push_back(v);
        }
        if (fixed.empty() || fixed.size() > static_cast<std::size_t>(target))
            throw std::runtime_error("wrong prefix size");
        Decision search(compatible, fixed);
        if (search.complete(target - fixed.size())) {
            fixed.insert(fixed.end(), search.chosen.begin(), search.chosen.end());
            std::sort(fixed.begin(), fixed.end());
            for (int v : fixed)
                std::cout << word(v) << '\n';
            std::cerr << "FOUND " << fixed.size() << " at line " << index << std::endl;
            return 0;
        }
        nodes += search.nodes;
        ++checked;
        if (checked % 10000 == 0)
            std::cerr << "checked " << checked << std::endl;
    }
    auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cerr << "checked=" << checked << " decisions_nodes=" << nodes
              << " extensions=0 seconds=" << seconds << std::endl;
}
