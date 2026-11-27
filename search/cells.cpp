// Complete a code by enumerating configurations in its first/last-symbol cells.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = __uint128_t; // the 81 possible middle strings in a cell
using Profile = std::array<int, 9>;
using Options = std::array<Bits, 9>;
using Moves = std::array<std::array<Options, 81>, 9>;
int first_bit(Bits x) {
    auto low = static_cast<std::uint64_t>(x);
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(static_cast<std::uint64_t>(x >> 64));
}
int population(Bits x) {
    return __builtin_popcountll(static_cast<std::uint64_t>(x)) +
           __builtin_popcountll(static_cast<std::uint64_t>(x >> 64));
}
constexpr Bits all_words = (Bits(1) << 81) - 1;
std::string word(int index) {
    std::string w(6, '0');
    for (int i = 5; i >= 0; --i) {
        w[i] += index % 3;
        index /= 3;
    }
    return w;
}
int distance(const std::string &a, const std::string &b) {
    std::array<int, 7> last{0, 1, 2, 3, 4, 5, 6}, row{};
    for (int i = 1; i <= 6; ++i) {
        row[0] = i;
        for (int j = 1; j <= 6; ++j)
            row[j] = std::min({last[j] + 1, row[j - 1] + 1, last[j - 1] + (a[i - 1] != b[j - 1])});
        last = row;
    }
    return last[6];
}
int id(int cell, int middle) {
    return (cell / 3) * 243 + 3 * middle + cell % 3;
}

struct Solver {
    Moves compat{};
    std::array<Bits, 9> witness{};
    std::uint64_t nodes = 0;
    Solver() {
        std::array<std::string, 729> words;
        for (int w = 0; w < 729; ++w)
            words[w] = word(w);
        for (int a = 0; a < 9; ++a)
            for (int i = 0; i < 81; ++i)
                for (int b = 0; b < 9; ++b)
                    for (int j = 0; j < 81; ++j)
                        if (distance(words[id(a, i)], words[id(b, j)]) >= 3)
                            compat[a][i][b] |= Bits(1) << j;
    }

    // Enumerate each increasing subset in a single cell. A true callback
    // return means that the caller has found what it needs and may stop early.
    template <class Emit>
    bool subsets(int cell, Bits options, int needed, Bits chosen, const Emit &emit) const {
        if (needed == 0)
            return emit(chosen);
        if (needed == 1) {
            while (options) {
                Bits bit = options & -options;
                options ^= bit;
                if (emit(chosen | bit))
                    return true;
            }
            return false;
        }
        while (population(options) >= needed) {
            int v = first_bit(options);
            Bits bit = Bits(1) << v;
            options ^= bit;
            if (subsets(cell, options & compat[cell][v][cell], needed - 1, chosen | bit, emit))
                return true;
        }
        return false;
    }

    bool recurse(const Options &available, const Profile &wanted, int unfinished) {
        ++nodes;
        if (!unfinished)
            return true;
        // Prefer a cell with few ways of meeting its quota.
        std::array<int, 9> order{};
        int length = 0;
        for (int cell = 3; cell < 9; ++cell)
            if (unfinished & (1 << cell)) {
                if (population(available[cell]) < wanted[cell])
                    return false;
                order[length++] = cell;
            }
        auto tightness = [&](int c) { return population(available[c]) - 2 * wanted[c]; };
        std::sort(order.begin(), order.begin() + length,
                  [&](int a, int b) { return tightness(a) < tightness(b); });
        constexpr int cap = 8;
        int best_count = cap + 1, selected = order[0];
        std::array<Bits, cap> best_choices{};
        for (int i = 0; i < length; ++i) {
            int c = order[i], count = 0;
            std::array<Bits, cap> choices{};
            subsets(c, available[c], wanted[c], 0, [&](Bits pattern) {
                if (count < cap)
                    choices[count] = pattern;
                return ++count >= best_count;
            });
            if (count == 0)
                return false;
            if (count < best_count) {
                selected = c;
                best_count = count;
                best_choices = choices;
                if (count == 1)
                    break;
            }
        }
        auto try_pattern = [&](Bits pattern) {
            witness[selected] = pattern;
            Options rest = available;
            int remaining = unfinished ^ (1 << selected);
            for (Bits p = pattern; p; p &= p - 1) {
                const auto &compatible = compat[selected][first_bit(p)];
                for (int k = 3; k < 9; ++k)
                    rest[k] &= compatible[k];
            }
            return recurse(rest, wanted, remaining);
        };
        if (best_count > cap)
            return subsets(selected, available[selected], wanted[selected], 0, try_pattern);
        for (int i = 0; i < best_count; ++i)
            if (try_pattern(best_choices[i]))
                return true;
        return false;
    }

    Options options(const unsigned char *fixed, int size) const {
        Options result;
        result.fill(all_words);
        for (int i = 0; i < size; ++i) {
            int cell = fixed[i] % 3, middle = fixed[i] / 3;
            for (int k = 3; k < 9; ++k)
                result[k] &= compat[cell][middle][k];
        }
        return result;
    }
    int capacity(int cell, Bits choices) const {
        int best = 0;
        auto visit = [&](auto &&self, Bits rest, int size) -> void {
            best = std::max(best, size);
            while (rest && size + population(rest) > best) {
                int v = first_bit(rest);
                rest &= rest - 1;
                self(self, rest & compat[cell][v][cell], size + 1);
            }
        };
        visit(visit, choices, 0);
        return best;
    }

    // Independent second check of the unbalanced cases. Choose a largest
    // first-symbol class as class 0. All last-symbol classes have size at most 15.
    bool total_possible(const Options &opts, Profile p, int largest, int target) {
        std::array<int, 9> caps{};
        for (int c = 3; c < 9; ++c)
            caps[c] = capacity(c, opts[c]);
        auto distribute = [&](auto &&self, int c, int needed, int room) -> bool {
            if (c == 9)
                return needed == 0 && complete(opts, p);
            int later = room - caps[c];
            for (int v = std::max(0, needed - later); v <= std::min(caps[c], needed); ++v) {
                p[c] = v;
                if (c == 5 && p[3] + p[4] + p[5] > largest)
                    continue;
                if (c >= 6 && p[c - 6] + p[c - 3] + p[c] > 15)
                    continue;
                if (c == 8 && p[6] + p[7] + p[8] > largest)
                    continue;
                if (self(self, c + 1, needed - v, later))
                    return true;
            }
            return false;
        };
        int sum = 0;
        for (int c = 3; c < 9; ++c)
            sum += caps[c];
        return distribute(distribute, 3, target - largest, sum);
    }

    bool complete(const Options &opts, const Profile &p) {
        witness.fill(0);
        int pending = 0;
        for (int k = 3; k < 9; ++k)
            if (p[k])
                pending |= 1 << k;
        return recurse(opts, p, pending);
    }
};

int symbol_swap(int w) {
    int result = 0, place = 1;
    for (int i = 0; i < 5; ++i) {
        int s = w % 3;
        w /= 3;
        result += (s ? 3 - s : 0) * place;
        place *= 3;
    }
    return result;
}

int main(int argc, char **argv) {
    if (argc < 4 || argc > 7) {
        std::cerr << "Usage: cells profiles.txt|sum36|sum35 suffixes.bin fixed_size [start [end "
                     "[step]]]\n";
        return 2;
    }
    std::string mode = argv[1];
    int target = mode == "sum36" ? 36 : mode == "sum35" ? 35 : 0;
    std::ifstream profiles, binary(argv[2], std::ios::binary);
    if (!target)
        profiles.open(mode);
    int size = std::stoi(argv[3]);
    if ((!target && !profiles) || !binary || size < 1 || size > 15)
        throw std::runtime_error("invalid inputs");
    std::uint64_t begin = argc >= 5 ? std::stoull(argv[4]) : 0;
    binary.seekg(0, std::ios::end);
    std::uint64_t bytes = binary.tellg(), n = bytes / size;
    if (n * size != bytes)
        throw std::runtime_error("truncated seed file");
    std::uint64_t end = argc >= 6 ? std::min<std::uint64_t>(n, std::stoull(argv[5])) : n;
    int step = argc >= 7 ? std::stoi(argv[6]) : 1;
    if (step < 1)
        throw std::runtime_error("step must be positive");
    Profile profile;
    std::array<std::vector<Profile>, 4096> tables;
    while (!target && profiles >> profile[0]) {
        for (int i = 1; i < 9; ++i)
            if (!(profiles >> profile[i]))
                throw std::runtime_error("short table");
        if (std::any_of(profile.begin(), profile.end(),
                        [](int count) { return count < 0 || count > 15; }) ||
            profile[0] + profile[1] + profile[2] != size)
            throw std::runtime_error("invalid profile");
        tables[profile[0] * 256 + profile[1] * 16 + profile[2]].push_back(profile);
    }
    Solver solver;
    std::array<unsigned char, 16> fixed{}, mirror{};
    std::array<int, 243> trans{};
    for (int w = 0; w < 243; ++w)
        trans[w] = symbol_swap(w);
    std::uint64_t read = 0, retained = 0, cases = 0;
    using Clock = std::chrono::steady_clock;
    auto start = Clock::now();
    binary.seekg(begin * size);
    for (std::uint64_t i = begin; i < end; i += step) {
        if (step != 1)
            binary.seekg(i * size);
        if (!binary.read(reinterpret_cast<char *>(fixed.data()), size))
            throw std::runtime_error("short seed");
        ++read;
        if (read % 1000000 == 0)
            std::cerr << "processed " << read << " seeds" << std::endl;
        std::array<int, 3> counts{};
        for (int j = 0; j < size; ++j)
            ++counts[fixed[j] % 3];
        int signature = counts[0] * 256 + counts[1] * 16 + counts[2];
        if (!target && tables[signature].empty())
            continue;
        // For the uniform 4-by-cell profile (its only assigned table), the
        // swap of 1 and 2 preserves quotas. One seed per pair suffices.
        const auto &group = tables[signature];
        if (signature == 0x444 && group.size() == 1 &&
            std::all_of(group[0].begin(), group[0].end(), [](int x) { return x == 4; })) {
            for (int j = 0; j < size; ++j)
                mirror[j] = trans[fixed[j]];
            std::sort(mirror.begin(), mirror.begin() + size);
            if (std::lexicographical_compare(mirror.begin(), mirror.begin() + size, fixed.begin(),
                                             fixed.begin() + size))
                continue;
        }
        auto opts = solver.options(fixed.data(), size);
        ++retained;
        auto print_solution = [&]() {
            std::vector<int> result(fixed.begin(), fixed.begin() + size);
            for (int c = 3; c < 9; ++c)
                for (Bits set = solver.witness[c]; set; set &= set - 1)
                    result.push_back(id(c, first_bit(set)));
            std::sort(result.begin(), result.end());
            for (int v : result)
                std::cout << word(v) << '\n';
            std::cerr << "FOUND " << result.size() << " at seed " << i << std::endl;
        };
        if (target) {
            ++cases;
            Profile quotas{};
            std::copy(counts.begin(), counts.end(), quotas.begin());
            if (solver.total_possible(opts, quotas, size, target)) {
                print_solution();
                return 0;
            }
        } else {
            for (const auto &p : group) {
                ++cases;
                if (solver.complete(opts, p)) {
                    print_solution();
                    return 0;
                }
            }
        }
    }
    double seconds = std::chrono::duration<double>(Clock::now() - start).count();
    std::cerr << "read=" << read << " retained=" << retained << " cases=" << cases
              << " nodes=" << solver.nodes << " extensions=0 seconds=" << seconds << std::endl;
}
