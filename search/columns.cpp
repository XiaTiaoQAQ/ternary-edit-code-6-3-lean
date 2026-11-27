// Independent verification of balanced cases. No equivalence classes are used.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = __uint128_t;
constexpr Bits full = (Bits(1) << 81) - 1;
int pop(Bits x) {
    return __builtin_popcountll(static_cast<std::uint64_t>(x)) +
           __builtin_popcountll(static_cast<std::uint64_t>(x >> 64));
}
int first(Bits x) {
    auto low = static_cast<std::uint64_t>(x);
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(static_cast<std::uint64_t>(x >> 64));
}
struct Set {
    Bits row[2]{};
    int minimum() const {
        return row[0] ? first(row[0]) : 81 + first(row[1]);
    }
    void erase(int v) {
        row[v / 81] &= ~(Bits(1) << (v % 81));
    }
    void add(int v) {
        row[v / 81] |= Bits(1) << (v % 81);
    }
    Set intersect(const Set &b) const {
        return {row[0] & b.row[0], row[1] & b.row[1]};
    }
};
using Choices = std::array<Set, 3>;
struct EditGraph {
    std::array<std::array<Choices, 162>, 3> allowed{};
    std::array<Choices, 243> from_zero{};
    static std::string word(int w) {
        std::string s(6, '0');
        for (int i = 5; i >= 0; --i) {
            s[i] += w % 3;
            w /= 3;
        }
        return s;
    }
    static int word_id(int column, int v) {
        return 243 * (1 + v / 81) + 3 * (v % 81) + column;
    }
    EditGraph() {
        std::array<std::string, 729> words;
        std::array<std::array<int, 6>, 729> shadows{};
        for (int i = 0; i < 729; ++i) {
            words[i] = word(i);
            for (int k = 0; k < 6; ++k) {
                int z = 0;
                for (int j = 0; j < 6; ++j)
                    if (j != k)
                        z = 3 * z + words[i][j] - '0';
                shadows[i][k] = z;
            }
        }
        for (int i = 0; i < 729; ++i)
            for (int c = 0; c < 3; ++c)
                for (int v = 0; v < 162; ++v) {
                    int j = word_id(c, v), hamming = 0;
                    for (int t = 0; t < 6; ++t)
                        hamming += words[i][t] != words[j][t];
                    if (hamming < 3)
                        continue;
                    bool common = false;
                    for (int a : shadows[i])
                        for (int b : shadows[j])
                            if (a == b) {
                                common = true;
                                break;
                            }
                    if (common)
                        continue;
                    if (i < 243)
                        from_zero[i][c].add(v);
                    else
                        allowed[i % 3][81 * (i / 243 - 1) + (i % 243) / 3][c].add(v);
                }
    }
};

struct Completion {
    const EditGraph &graph;
    Choices witness{};
    explicit Completion(const EditGraph &g) : graph(g) {}

    int cell_capacity(int col, int side, Bits available) const {
        int best = 0;
        auto branch = [&](auto &&self, Bits pending, int size) -> void {
            if (size > best)
                best = size;
            while (pending && size + pop(pending) > best) {
                int local = first(pending);
                pending &= pending - 1;
                self(self, pending & graph.allowed[col][81 * side + local][col].row[side],
                     size + 1);
            }
        };
        branch(branch, available, 0);
        return best;
    }

    template <class Emit>
    bool single(int col, int side, Bits available, int need, Bits chosen, const Emit &emit) const {
        if (!need)
            return emit(chosen);
        if (need == 1) {
            while (available) {
                Bits bit = available & -available;
                available ^= bit;
                if (emit(chosen | bit))
                    return true;
            }
            return false;
        }
        while (pop(available) >= need) {
            int v = first(available);
            Bits bit = Bits(1) << v;
            available ^= bit;
            if (single(col, side, available & graph.allowed[col][side * 81 + v][col].row[side],
                       need - 1, chosen | bit, emit))
                return true;
        }
        return false;
    }

    template <class Emit>
    bool column_patterns(int col, Set opts, int a, int b, const Emit &emit) const {
        if (pop(opts.row[0]) < a || pop(opts.row[1]) < b)
            return false;
        int side = pop(opts.row[0]) - 2 * a <= pop(opts.row[1]) - 2 * b ? 0 : 1;
        int other = 1 - side;
        return single(col, side, opts.row[side], side ? b : a, 0, [&](Bits picked) {
            Bits allowed = opts.row[other];
            for (Bits p = picked; p; p &= p - 1)
                allowed &= graph.allowed[col][81 * side + first(p)][col].row[other];
            return single(col, other, allowed, side ? a : b, 0, [&](Bits tail) {
                Set s{};
                s.row[side] = picked;
                s.row[other] = tail;
                return emit(s);
            });
        });
    }

    bool columns(const Choices &opts, const std::array<int, 3> &a, const std::array<int, 3> &b,
                 int active) {
        if (!(active & (active - 1))) {
            int c = __builtin_ctz(active);
            return column_patterns(c, opts[c], a[c], b[c], [&](Set s) {
                witness[c] = s;
                return true;
            });
        }
        constexpr int cap = 4;
        std::array<Set, cap> best_options{};
        int best = cap + 1, selected = __builtin_ctz(active);
        for (int c = 0; c < 3; ++c)
            if (active & (1 << c)) {
                std::array<Set, cap> test{};
                int count = 0;
                column_patterns(c, opts[c], a[c], b[c], [&](Set s) {
                    if (count < cap)
                        test[count] = s;
                    return ++count >= best;
                });
                if (!count)
                    return false;
                if (count < best) {
                    best = count;
                    best_options = test;
                    selected = c;
                    if (count == 1)
                        break;
                }
            }
        int next = active ^ (1 << selected);
        auto visit = [&](Set s) {
            auto remaining = opts;
            for (int row = 0; row < 2; ++row)
                for (Bits bits = s.row[row]; bits; bits &= bits - 1) {
                    const auto &mask = graph.allowed[selected][81 * row + first(bits)];
                    for (int c = 0; c < 3; ++c)
                        if (next & (1 << c))
                            remaining[c] = remaining[c].intersect(mask[c]);
                }
            witness[selected] = s;
            return columns(remaining, a, b, next);
        };
        if (best > cap)
            return column_patterns(selected, opts[selected], a[selected], b[selected], visit);
        for (int k = 0; k < best; ++k)
            if (visit(best_options[k]))
                return true;
        return false;
    }

    bool complete(const Choices &opts, const std::array<int, 3> &totals, int target) {
        std::array<int, 3> lo{}, hi{};
        for (int c = 0; c < 3; ++c) {
            int cap_a = cell_capacity(c, 0, opts[c].row[0]);
            int cap_b = cell_capacity(c, 1, opts[c].row[1]);
            lo[c] = std::max(0, totals[c] - cap_b);
            hi[c] = std::min(totals[c], cap_a);
            if (lo[c] > hi[c])
                return false;
        }
        for (int x = lo[0]; x <= hi[0]; ++x)
            for (int y = std::max(lo[1], target - x - hi[2]);
                 y <= std::min(hi[1], target - x - lo[2]); ++y) {
                std::array<int, 3> a{x, y, target - x - y},
                    b{totals[0] - x, totals[1] - y, totals[2] - a[2]};
                if (columns(opts, a, b, 7))
                    return true;
            }
        return false;
    }
};

int main(int argc, char **argv) {
    if (argc < 2 || argc > 9) {
        std::cerr << "Usage: columns seeds.bin [begin end step [row1 col0 col1 col2]]\n";
        return 2;
    }
    std::ifstream in(argv[1], std::ios::binary);
    if (!in)
        throw std::runtime_error("missing input");
    in.seekg(0, std::ios::end);
    std::uint64_t bytes = in.tellg(), n = bytes / 12;
    if (n * 12 != bytes)
        throw std::runtime_error("short input");
    std::uint64_t begin = argc > 2 ? std::stoull(argv[2]) : 0;
    std::uint64_t end = argc > 3 ? std::min<std::uint64_t>(n, std::stoull(argv[3])) : n;
    int step = argc > 4 ? std::stoi(argv[4]) : 1;
    int row1 = argc > 5 ? std::stoi(argv[5]) : 12;
    std::array<int, 3> columns{argc > 6 ? std::stoi(argv[6]) : 12,
                               argc > 7 ? std::stoi(argv[7]) : 12,
                               argc > 8 ? std::stoi(argv[8]) : 12};
    if (step < 1 || row1 < 0 || *std::min_element(columns.begin(), columns.end()) < 0)
        throw std::runtime_error("invalid steps or counts");
    EditGraph graph;
    Completion decision(graph);
    std::array<unsigned char, 12> fixed;
    std::uint64_t checked = 0;
    auto start = std::chrono::steady_clock::now();
    in.seekg(begin * 12);
    for (auto i = begin; i < end; i += step) {
        if (step != 1)
            in.seekg(i * 12);
        if (!in.read(reinterpret_cast<char *>(fixed.data()), 12))
            throw std::runtime_error("short read");
        Choices opts;
        opts.fill(Set{full, full});
        auto needs = columns;
        for (int w : fixed) {
            --needs[w % 3];
            for (int c = 0; c < 3; ++c)
                opts[c] = opts[c].intersect(graph.from_zero[w][c]);
        }
        if (decision.complete(opts, needs, row1)) {
            std::vector<int> answer(fixed.begin(), fixed.end());
            for (int c = 0; c < 3; ++c)
                for (Set s = decision.witness[c]; s.row[0] || s.row[1];) {
                    int v = s.minimum();
                    s.erase(v);
                    answer.push_back(EditGraph::word_id(c, v));
                }
            std::sort(answer.begin(), answer.end());
            for (int v : answer)
                std::cout << EditGraph::word(v) << '\n';
            std::cerr << "FOUND " << answer.size() << " at " << i << std::endl;
            return 0;
        }
        ++checked;
        if (checked % 1000000 == 0)
            std::cerr << "checked " << checked << std::endl;
    }
    auto sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cerr << "checked=" << checked << " extensions=0 seconds=" << sec << std::endl;
}
