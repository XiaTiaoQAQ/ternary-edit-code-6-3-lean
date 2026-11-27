"""Enumerate the graph on size-twelve leading classes and count all directed three-step closed walks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

SOURCE = Path(__file__).resolve().parent
VERTICES = 45_325_712
SHARD_SIZE = 65_536
CATALOG_SHA256 = "50af307c647cacde85505cf395754da77d8c262f29eb2cc01059bb2b4af7994d"


def sha256(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(8 << 20), b""):
            result.update(block)
    return result.hexdigest()


def compile_program(name, work):
    exe = work / name
    src = SOURCE / (name + ".cpp")
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-pthread",
                    str(src), "-o", str(exe)], check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True, help="directory for the catalog and adjacency shards")
    parser.add_argument("--catalog", type=Path, help="suffix-12.binary from research.py upper")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("workers must be positive")
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    catalog = args.catalog.resolve() if args.catalog else work / "suffix-12.binary"
    if args.catalog is None and not catalog.is_file():
        printer = compile_program("suffixes", work)
        pending = catalog.with_suffix(".pending")
        try:
            with pending.open("wb") as data:
                subprocess.run([str(printer), "12", "binary"], stdout=data, check=True)
            pending.replace(catalog)
        finally:
            pending.unlink(missing_ok=True)
    if sha256(catalog) != CATALOG_SHA256:
        raise ValueError("The input differs from the published size-twelve catalog")
    producer = compile_program("row_edges", work)
    checker = compile_program("row_triangles", work)
    subprocess.run([str(checker), "--self-test"], check=True)
    positive = subprocess.check_output([str(checker), "--positive", str(SOURCE.parent / "code35.txt")], text=True)
    # Resuming after a source change uses a freshly named directory of adjacency shards.
    version = sha256(SOURCE / "row_edges.cpp")[:16]
    shards = work / ("adjacency-" + version)
    with (work / "row-generation.log").open("a") as log:
        subprocess.run([str(producer), str(catalog), str(shards), "0", str(VERTICES),
                        str(SHARD_SIZE), str(args.workers)], stdout=log, check=True)
    output = subprocess.check_output([str(checker), str(catalog), str(shards),
                                     str(SHARD_SIZE), str(args.workers)], text=True)
    words = output.split()
    counts = {name: int(n) for name, n in zip(words[::2], words[1::2])}
    if counts.get("vertices") != VERTICES or counts.get("closed_walks_length_three") != 0:
        raise ValueError("Unexpected directed row-graph census: " + output.strip())
    label, number = positive.split()
    if label != "positive_33_word_closed_walks" or int(number) < 3:
        raise ValueError("The known 33-word subcode failed its positive control")
    counts[label] = int(number)
    counts["catalog_sha256"] = CATALOG_SHA256
    report = json.dumps(counts, indent=2) + "\n"
    (work / "row-graph.json").write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
