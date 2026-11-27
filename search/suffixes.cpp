// Exhaustive catalog of fixed-length five ternary codes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = __uint128_t;
constexpr int small_count = 81;
constexpr Mask full = (Mask(1) << small_count) - 1;
int first_bit(Mask value) {
    auto lo = static_cast<std::uint64_t>(value);
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(static_cast<std::uint64_t>(value >> 64));
}
int population(Mask value) {
    return __builtin_popcountll(static_cast<std::uint64_t>(value)) +
           __builtin_popcountll(static_cast<std::uint64_t>(value >> 64));
}

std::string ternary(int value, int length) {
    std::string word(length, '0');
    for (int i = length - 1; i >= 0; --i) {
        word[i] += value % 3;
        value /= 3;
    }
    return word;
}

int edit_distance(const std::string &u, const std::string &v) {
    std::array<int, 6> previous{0, 1, 2, 3, 4, 5}, next{};
    for (int i = 1; i <= 5; ++i) {
        next[0] = i;
        for (int j = 1; j <= 5; ++j)
            next[j] = std::min(
                {previous[j] + 1, next[j - 1] + 1, previous[j - 1] + (u[i - 1] != v[j - 1])});
        previous = next;
    }
    return previous[5];
}

using Compatibility = std::array<std::array<std::array<Mask, small_count>, 3>, 3>;

struct Enumerator {
    Compatibility ok{};
    std::array<std::vector<Mask>, small_count + 1> base;
    std::uint64_t total = 0;
    std::string mode;
    std::array<std::uint64_t, 4096> frequencies{};

    explicit Enumerator(const std::string &requested) : mode(requested) {
        std::array<std::string, 243> words;
        for (int i = 0; i < 243; ++i)
            words[i] = ternary(i, 5);
        for (int u = 0; u < 243; ++u)
            for (int v = 0; v < 243; ++v)
                if (edit_distance(words[u], words[v]) >= 3)
                    ok[u / 81][v / 81][u % 81] |= Mask(1) << (v % 81);
        same_group(0, full, 0);
    }

    // Precompute all legal subsets within one first-symbol class.
    void same_group(Mask selected, Mask options, int size) {
        base[size].push_back(selected);
        while (options) {
            int v = first_bit(options);
            Mask bit = Mask(1) << v;
            options ^= bit;
            same_group(selected | bit, options & ok[0][0][v], size + 1);
        }
    }

    Mask allowed(Mask fixed, int from, int to) const {
        Mask result = full;
        while (fixed) {
            int v = first_bit(fixed);
            fixed &= fixed - 1;
            result &= ok[from][to][v];
        }
        return result;
    }

    template <class Emit>
    void enumerate_group(int symbol, Mask choices, int need, Mask selected,
                         const Emit &emit) const {
        if (need == 0) {
            emit(selected);
            return;
        }
        if (need == 1) {
            while (choices) {
                Mask bit = choices & -choices;
                choices ^= bit;
                emit(selected | bit);
            }
            return;
        }
        while (population(choices) >= need) {
            int v = first_bit(choices);
            Mask bit = Mask(1) << v;
            choices ^= bit;
            enumerate_group(symbol, choices & ok[symbol][symbol][v], need - 1, selected | bit,
                            emit);
        }
    }

    void run(int wanted) {
        std::array<int, 3> order{0, 1, 2};
        do {
            int a = order[0], b = order[1], c = order[2];
            for (int m = (wanted + 2) / 3; m <= wanted && !base[m].empty(); ++m) {
                for (int n = (wanted - m + 1) / 2; n <= std::min(m, wanted - m); ++n) {
                    int t = wanted - m - n;
                    // Descending class size with ascending symbol as the tie breaker.
                    if ((m == n && a > b) || (n == t && b > c))
                        continue;
                    std::array<int, 3> counts{};
                    counts[a] = m;
                    counts[b] = n;
                    counts[c] = t;
                    int signature = 256 * counts[0] + 16 * counts[1] + counts[2];
                    for (Mask largest : base[m]) {
                        Mask choices_b = allowed(largest, a, b), choices_c = allowed(largest, a, c);
                        enumerate_group(b, choices_b, n, 0, [&](Mask middle) {
                            auto options = choices_c & allowed(middle, b, c);
                            enumerate_group(c, options, t, 0, [&](Mask smallest) {
                                ++total;
                                ++frequencies[signature];
                                if (mode == "count")
                                    return;
                                std::array<Mask, 3> groups{};
                                groups[a] = largest;
                                groups[b] = middle;
                                groups[c] = smallest;
                                for (int symbol = 0; symbol < 3; ++symbol) {
                                    auto g = groups[symbol];
                                    while (g) {
                                        int v = first_bit(g);
                                        g &= g - 1;
                                        if (mode == "binary")
                                            std::cout.put(static_cast<char>(81 * symbol + v));
                                        else
                                            std::cout << 81 * symbol + v << ' ';
                                    }
                                }
                                if (mode == "text")
                                    std::cout << '\n';
                            });
                        });
                    }
                }
            }
        } while (std::next_permutation(order.begin(), order.end()));
    }
};

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "Usage: enumerate_suffixes size count|text|binary\n";
        return 2;
    }
    std::ios::sync_with_stdio(false);
    int k = std::stoi(argv[1]);
    if (k < 0 || k > 16)
        return 2;
    std::string mode = argv[2];
    if (mode != "count" && mode != "text" && mode != "binary")
        return 2;
    Enumerator gen(mode);
    gen.run(k);
    if (k == 12)
        for (int i = 0; i < 4096; ++i)
            if (gen.frequencies[i])
                std::cerr << "profile " << (i >> 8) << " " << ((i >> 4) & 15) << " " << (i & 15)
                          << " " << gen.frequencies[i] << '\n';
    if (!std::cout)
        throw std::runtime_error("writing suffix catalog failed");
    std::cerr << "length=5 size=" << k << " distinct_sets=" << gen.total << std::endl;
}
