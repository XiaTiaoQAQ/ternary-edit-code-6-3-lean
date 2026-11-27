"""Search and check ternary length-six codes with minimum Levenshtein distance three."""

import argparse
import hashlib
import itertools
import json
import os
import re
import subprocess
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORDS = tuple("".join(p) for p in itertools.product("012", repeat=6))
SIZES = {12: 45_325_712, 13: 821_520, 14: 5_628, 15: 78, 16: 0}


def distance(left, right):
    matrix = [[0] * (len(right) + 1) for _ in range(len(left) + 1)]
    matrix[0] = list(range(len(right) + 1))
    for i, x in enumerate(left, 1):
        matrix[i][0] = i
        for j, y in enumerate(right, 1):
            matrix[i][j] = min(matrix[i - 1][j] + 1, matrix[i][j - 1] + 1,
                               matrix[i - 1][j - 1] + (x != y))
    return matrix[-1][-1]


def outputs(w):
    result = {w}
    for i in range(len(w)):
        result.add(w[:i] + w[i + 1:])
        result.update(w[:i] + a + w[i + 1:] for a in "012")
    for i in range(len(w) + 1):
        result.update(w[:i] + a + w[i:] for a in "012")
    return result


def verify(words, size):
    if len(words) != size or len(set(words)) != size or any(w not in WORDS for w in words):
        raise ValueError("Invalid alphabet, lengths, cardinality or distinctness")
    hist = Counter(distance(a, b) for a, b in itertools.combinations(words, 2))
    if any(d < 3 for d in hist):
        raise ValueError(f"Two words are too close: {hist}")
    received = set()
    for w in words:
        ball = outputs(w)
        if received & ball:
            raise ValueError(f"Overlapping one-edit balls at {w}")
        received.update(ball)
    return dict(sorted(hist.items()))


def verify_witness():
    words = (HERE / "code35.txt").read_text().split()
    lean = (HERE / "Code35.lean").read_text()
    literals = lean.split("def code : List Word := [", 1)[1].split("set_option", 1)[0]
    lean_words = ["".join(re.findall(r"[012]", line)) for line in literals.splitlines()
                  if "[" in line]
    if words != lean_words:
        raise ValueError("Lean and text witnesses differ")
    return words, verify(words, 35)


def incidence():
    owners = defaultdict(list)
    for i, w in enumerate(WORDS):
        for received in outputs(w):
            owners[received].append(i)
    return owners


def write_graph(path):
    owners = incidence()
    adj = [set() for _ in WORDS]
    for sources in owners.values():
        for i, j in itertools.combinations(sources, 2):
            adj[i].add(j)
            adj[j].add(i)
    for i, j in itertools.combinations(range(len(WORDS)), 2):
        if (j in adj[i]) != (distance(WORDS[i], WORDS[j]) < 3):
            raise ValueError(f"Conflicting graph definitions at {WORDS[i]}, {WORDS[j]}")
    edges = sum(map(len, adj)) // 2
    if edges != 33_834:
        raise ValueError(f"Unexpected edge count {edges}")
    with path.open("w", encoding="ascii") as f:
        print(len(WORDS), edges, file=f)
        for row in adj:
            print(*(i + 1 for i in sorted(row)), file=f)


def find(args):
    from ortools.sat.python import cp_model

    owners = incidence()
    model = cp_model.CpModel()
    xs = [model.new_bool_var(f"x{i}") for i in range(len(WORDS))]
    for received, sources in sorted(owners.items()):
        if len(received) <= 6:
            model.add_at_most_one(xs[i] for i in sources)
    model.add(sum(xs) == args.target)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = args.workers
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.random_seed = args.seed
    solver.parameters.symmetry_level = 0
    status = solver.solve(model)
    print(solver.response_stats())
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        words = [w for x, w in zip(xs, WORDS) if solver.value(x)]
        print("Distance histogram", verify(words, args.target))
        if args.output:
            args.output.write_text("\n".join(words) + "\n", encoding="ascii")
        else:
            print("\n".join(words))


def run_catalog(binary, directory, k, mode):
    target = directory / f"suffix-{k}.{mode}"
    with target.open("wb") as f:
        result = subprocess.run([binary, str(k), mode], stdout=f, stderr=subprocess.PIPE,
                                check=True, text=True)
    match = re.search(r"length=5 size=(\d+) distinct_sets=(\d+)", result.stderr)
    if not match or tuple(map(int, match.groups())) != (k, SIZES[k]):
        raise ValueError(f"Unexpected catalog size for {k}: {result.stderr}")
    if mode == "binary" and target.stat().st_size != k * SIZES[k]:
        raise ValueError(f"Wrong binary length for {k}")
    (directory / f"catalog-{k}-{mode}.log").write_text(result.stderr)
    return target, result.stderr


def check_profiles(profile_file, census):
    # Reversal gives the same frequency types at the end as at the beginning.
    types = {tuple(map(int, line.split()[1:4])) for line in census.splitlines()
             if line.startswith("profile ")}
    total = sum(int(line.split()[4]) for line in census.splitlines() if line.startswith("profile "))
    if total != SIZES[12]:
        raise ValueError("Incomplete frequency table")
    possible = set()
    for a, b in itertools.product(types, repeat=2):
        c = tuple(12 - x - y for x, y in zip(a, b))
        matrix = (a, b, c)
        if c in types and all(col in types for col in zip(*matrix)):
            possible.add(matrix)
    covered = set()
    for line in profile_file.read_text().splitlines():
        v = tuple(map(int, line.split()))
        if len(v) != 9:
            raise ValueError("Not a 3-by-3 matrix")
        matrix = (v[:3], v[3:6], v[6:])
        for m in (matrix, tuple(zip(*matrix))):
            for perm in itertools.permutations(range(3)):
                covered.add(tuple(tuple(m[i][j] for j in perm) for i in perm))
    if covered != possible:
        raise ValueError("Assigned profiles do not cover every possible matrix")
    return len(possible)


def search_output(command, log_path, target):
    result = subprocess.run(list(map(str, command)), capture_output=True, check=True, text=True)
    log_path.write_text(result.stderr)
    if result.stdout.strip():
        words = result.stdout.split()
        verify(words, target)
        return words, {}
    if "extensions=0" not in result.stderr:
        raise ValueError(f"Incomplete result: {log_path}")
    fields = dict(re.findall(r"(\w+)=(\d+)(?=\s|$)", result.stderr))
    return [], {k: int(v) for k, v in fields.items()}


class Found36(Exception):
    pass


def run_parts(name, commands, directory, workers, expected, key):
    def part(pair):
        index, command = pair
        path = directory / f"{name}-{index}.log"
        return search_output(command, path, 36)

    tally = Counter()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for words, fields in pool.map(part, enumerate(commands)):
            if words:
                path = directory / "code36.txt"
                path.write_text("\n".join(words) + "\n")
                raise Found36("Verified 36-word code\n" + "\n".join(words))
            tally.update(fields)
    if tally[key] != expected:
        raise ValueError(f"{name}: checked {tally[key]}, expected {expected}")
    print(name, json.dumps(tally), flush=True)
    return dict(tally)


def positive_controls(words, programs, graph, directory):
    fixed = [int(w[1:], 3) for w in words if w[0] == "0"]
    counts = [sum(w[0] == a and w[-1] == b for w in words) for a in "012" for b in "012"]
    binary = directory / "positive.bin"
    binary.write_bytes(bytes(fixed))
    text_file = directory / "positive.txt"
    text_file.write_text(" ".join(map(str, fixed)) + "\n")
    profile = directory / "positive-profile.txt"
    profile.write_text(" ".join(map(str, counts)) + "\n")
    cols = [sum(counts[j::3]) for j in range(3)]
    commands = {
        "prefix": [programs["prefix"], graph, text_file, 35],
        "cells": [programs["cells"], profile, binary, len(fixed)],
        "cell-total": [programs["cells"], "sum35", binary, len(fixed)],
        "columns": [programs["columns"], binary, 0, 1, 1, sum(counts[3:6]), *cols],
    }
    for name, cmd in commands.items():
        found, _ = search_output(cmd, directory / f"positive-{name}.log", 35)
        if len(found) != 35:
            raise ValueError(f"Positive control failed in {name}")


def upper(args, directory):
    directory.mkdir(parents=True, exist_ok=True)
    source = HERE / "search"
    programs = {}
    for name in ("suffixes", "prefix", "cells", "columns", "check_catalog"):
        binary = directory / name
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-Wall", "-Wextra",
                        str(source / f"{name}.cpp"), "-o", str(binary)], check=True)
        programs[name] = binary
    witness, hist = verify_witness()
    graph = directory / "conflicts.graph"
    write_graph(graph)
    positive_controls(witness, programs, graph, directory)
    print("Verified four positive controls", flush=True)
    summary = {
        "distance_histogram_35": hist, "suffix_counts": SIZES,
        "code35_sha256": hashlib.sha256((HERE / "code35.txt").read_bytes()).hexdigest(),
        "graph_sha256": hashlib.sha256(graph.read_bytes()).hexdigest(),
    }
    run_catalog(programs["suffixes"], directory, 16, "count")
    balanced, census = run_catalog(programs["suffixes"], directory, 12, "binary")
    use_cells = args.method in ("both", "cells")
    use_columns = args.method in ("both", "columns")
    profile_file = source / "profiles.txt"
    if use_cells:
        summary["labeled_profiles"] = check_profiles(profile_file, census)

    def check_catalog(k, catalog):
        result = subprocess.run([programs["check_catalog"], str(k), catalog], check=True,
                                text=True, capture_output=True)
        expected = f"size={k} identical_distinct_records={SIZES[k]}"
        if result.stdout.strip() != expected:
            raise ValueError(f"Catalog cross-check failed for {k}: {result.stdout}")
        (directory / f"independent-catalog-{k}.log").write_text(result.stdout)
        print(expected, flush=True)

    if use_columns:
        empty_catalog, _ = run_catalog(programs["suffixes"], directory, 16, "binary")
        check_catalog(16, empty_catalog)
        check_catalog(12, balanced)

    def intervals(count):
        return [(count * i // args.workers, count * (i + 1) // args.workers)
                for i in range(args.workers)]

    for size in (15, 14, 13):
        if use_cells:
            catalog, _ = run_catalog(programs["suffixes"], directory, size, "text")
            cmds = [[programs["prefix"], graph, catalog, 36, i, args.workers]
                    for i in range(args.workers)]
            name = f"unbalanced-prefix-{size}"
            summary[name] = run_parts(name, cmds, directory, args.workers, SIZES[size], "checked")
        if use_columns:
            catalog, _ = run_catalog(programs["suffixes"], directory, size, "binary")
            check_catalog(size, catalog)
            cmds = [[programs["cells"], "sum36", catalog, size, start, end]
                    for start, end in intervals(SIZES[size])]
            name = f"unbalanced-cells-{size}"
            summary[name] = run_parts(name, cmds, directory, args.workers, SIZES[size], "read")
    if use_cells:
        cmds = [[programs["cells"], profile_file, balanced, 12, start, end]
                for start, end in intervals(SIZES[12])]
        summary["balanced-cells"] = run_parts("balanced-cells", cmds, directory, args.workers,
                                              SIZES[12], "read")
    if use_columns:
        cmds = [[programs["columns"], balanced, start, end] for start, end in intervals(SIZES[12])]
        summary["balanced-columns"] = run_parts("balanced-columns", cmds, directory, args.workers,
                                                SIZES[12], "checked")
    (directory / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("Exhaustive search finished. No ternary length-six 36-word code has distance at least 3.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    verifier = sub.add_parser("verify", help="match the Lean data and recompute all pair distances")
    verifier.add_argument("--lean", help="also invoke this Lean binary on the certificate")
    finder = sub.add_parser("find", help="unrestricted CP-SAT feasibility search (requires ortools)")
    finder.add_argument("--target", type=int, choices=(35, 36), default=35)
    finder.add_argument("--seconds", type=int, default=180)
    finder.add_argument("--workers", type=int, default=3)
    finder.add_argument("--seed", type=int, default=23)
    finder.add_argument("--output", type=Path)
    checker = sub.add_parser("upper", help="compile and run exhaustive decision procedures")
    checker.add_argument("--method", choices=("cells", "columns", "both"), default="both")
    checker.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    checker.add_argument("--work-dir", type=Path, help="retain generated catalogs, binaries and logs")
    args = parser.parse_args()
    if getattr(args, "workers", 1) < 1:
        parser.error("workers must be positive")
    if args.command == "verify":
        _, hist = verify_witness()
        print("35 words, 595 pairs, distance histogram", hist)
        if args.lean:
            subprocess.run([args.lean, str(HERE / "Code35.lean")], check=True)
    elif args.command == "find":
        find(args)
    else:
        try:
            if args.work_dir:
                upper(args, args.work_dir.resolve())
            else:
                with tempfile.TemporaryDirectory(prefix="ternary-edit-six-") as work:
                    upper(args, Path(work))
        except Found36 as found:
            print(found)


if __name__ == "__main__":
    main()
