"""Check the six-letter optimum using the official Lean 4.14.0 toolchain."""
import argparse
import filecmp
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from heapq import heapify, heappop, heappush
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from time import monotonic

SOURCE = Path(__file__).resolve().parent
BASE = SOURCE.parent
RESEARCH = BASE.parent
FINAL = "SixOptimum"
AXIOMS = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}


def same_write(path, data):
    if not path.is_file() or path.read_bytes() != data:
        path.write_bytes(data)


def fingerprint(paths, version):
    digest = hashlib.sha256(version.encode())
    for path in sorted(paths):
        digest.update(path.name.encode())
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def call(args, work, env, log):
    with log.open("w", encoding="utf-8") as out:
        result = subprocess.run(args, cwd=work, env=env, stdout=out, stderr=out)
    if result.returncode:
        raise RuntimeError(f"{log.name}\n{log.read_text(errors='replace')[-4000:]}")


def generated_inputs_ready(work, stamp, manifest, key):
    if not stamp.is_file() or stamp.read_text() != key or not manifest.is_file():
        return False
    return all((work / name).is_file() for name in json.loads(manifest.read_text()))


def install_inputs(work, sources, stamp, manifest, key):
    names = []
    for path in sorted(sources):
        same_write(work / path.name, path.read_bytes())
        names.append(path.name)
    same_write(manifest, json.dumps(names).encode())
    same_write(stamp, key.encode())


def prepare_base(work, lean, env, version):
    original = [RESEARCH / "Code35.lean"]
    original += [p for p in BASE.iterdir() if p.is_file() and p.suffix in {".lean", ".gz", ".py", ".json"}]
    stamp = work / "base-sources.sha256"
    manifest = work / "base-generated-files.json"
    key = fingerprint(original, version)
    if generated_inputs_ready(work, stamp, manifest, key):
        return
    print("Generating the kernel proof sources and finite certificates.", flush=True)
    with tempfile.TemporaryDirectory(prefix="base-sources-", dir=work) as folder:
        staged = Path(folder)
        call([sys.executable, str(BASE / "verify.py"), "--lean", lean, "--scope", "all",
              "--emit-sources", "--work-dir", str(staged)], staged, env, work / "base-generation.log")
        files = [p for p in staged.iterdir() if p.is_file() and p.suffix in {".lean", ".gz", ".py", ".json"}]
        install_inputs(work, files, stamp, manifest, key)


def prepare(work, cxx, env):
    for p in SOURCE.glob("*.lean"):
        same_write(work / p.name, p.read_bytes())
    for name in ["make_thirteen_store.py", "make_cross_data.py"]:
        same_write(work / name, (SOURCE / name).read_bytes())
    with tarfile.open(SOURCE / "finite-cases.tar.gz", "r:gz") as archive:
        for member in archive:
            if not member.isfile() or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", member.name):
                raise ValueError(f"Invalid proof module {member.name}")
            same_write(work / member.name, archive.extractfile(member).read())

    source = RESEARCH / "search" / "suffixes.cpp"
    helpers = ["make_thirteen_store.py", "make_cross_data.py", "make_tables.py", "make_packed_db.py"]
    inputs = [source, *(work / name for name in helpers)]
    key = fingerprint(inputs, "size-13-catalog-v2")
    stamp = work / "generated-thirteen.sha256"
    manifest = work / "thirteen-generated-files.json"
    if generated_inputs_ready(work, stamp, manifest, key):
        return
    printer = work / "emit-five-catalog"
    call([cxx, "-std=c++17", "-O3", str(source), "-o", str(printer)],
         work, env, work / "compile-five-catalog.log")
    catalog = work / "suffix13.bin"
    with catalog.open("wb") as target, (work / "enumerate-size13.log").open("w") as log:
        subprocess.run([str(printer), "13", "binary"], cwd=work, env=env,
                       stdout=target, stderr=log, check=True)
    if catalog.stat().st_size != 13 * 821520:
        raise ValueError("Incorrect number of size-thirteen records")
    with tempfile.TemporaryDirectory(prefix="size-13-sources-", dir=work) as folder:
        staged = Path(folder)
        for name in helpers:
            shutil.copy2(work / name, staged / name)
        for script, args in [("make_thirteen_store.py", [str(catalog)]), ("make_cross_data.py", [])]:
            call([sys.executable, str(staged / script), *args], staged, env, work / f"{script}.log")
        install_inputs(work, staged.glob("*.lean"), stamp, manifest, key)


def dependencies(work, targets):
    graph = {}
    def collect(name):
        if name in graph:
            return
        src = work / (name + ".lean")
        if not src.is_file():
            return
        imports = []
        for line in src.open(encoding="utf-8"):
            if line.startswith("import "):
                imports.extend(m for m in line.split()[1:] if (work / (m + ".lean")).is_file())
        graph[name] = list(dict.fromkeys(imports))
        for child in imports:
            collect(child)
    for target in targets:
        collect(target)
    return graph


def build_modules(work, targets, lean, env, workers, library=None):
    graph = dependencies(work, targets)
    if any(t not in graph for t in targets):
        raise RuntimeError("Missing Lean module")
    waiting = {name: len(deps) for name, deps in graph.items()}
    consumers = defaultdict(list)
    for name, deps in graph.items():
        for dep in deps:
            consumers[dep].append(name)
    ready = [name for name, count in waiting.items() if count == 0]
    heapify(ready)
    started = monotonic()
    active = {}
    checked_at = work / "module-check-times"
    checked_at.mkdir(exist_ok=True)
    finished = 0
    rebuilt = 0

    def compile_one(name):
        flags = ["--load-dynlib=" + str(library)] if library else []
        pending = work / (name + ".pending.olean")
        try:
            call([lean, "-s", "65536", *flags, "-o", str(pending), name + ".lean"],
                 work, env, work / (name + ".log"))
            out = work / (name + ".olean")
            # When Lean produces identical proof objects, existing importers still use the same declarations.
            if not out.is_file() or not filecmp.cmp(out, pending, shallow=False):
                pending.replace(out)
            (checked_at / name).touch()
        finally:
            pending.unlink(missing_ok=True)

    def complete(name):
        nonlocal finished
        finished += 1
        for next_name in consumers[name]:
            waiting[next_name] -= 1
            if waiting[next_name] == 0:
                heappush(ready, next_name)

    with ThreadPoolExecutor(workers) as pool:
        while ready or active:
            while ready and len(active) < workers:
                name = heappop(ready)
                out = work / (name + ".olean")
                times = [(work / (name + ".lean")).stat().st_mtime_ns]
                times.extend((work / (dep + ".olean")).stat().st_mtime_ns for dep in graph[name])
                stamp = checked_at / name
                verified = max(out.stat().st_mtime_ns if out.is_file() else 0,
                               stamp.stat().st_mtime_ns if stamp.is_file() else 0)
                if out.is_file() and verified >= max(times):
                    complete(name)
                else:
                    active[pool.submit(compile_one, name)] = name
            if active:
                for future in wait(active, return_when=FIRST_COMPLETED).done:
                    name = active.pop(future)
                    future.result()
                    complete(name)
                    rebuilt += 1
                    if rebuilt % 50 == 0:
                        print(f"{rebuilt} modules checked, {len(graph) - finished} pending", flush=True)
    if finished != len(graph):
        raise RuntimeError("Dependency cycle in Lean modules")
    print(f"Checked {', '.join(targets)}. Rebuilt {rebuilt} modules in {monotonic()-started:.1f}s.", flush=True)


def compiled_library(work, lean, env, workers):
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    inc = prefix / "include"
    lib = prefix / "lib" / "lean"
    if not (inc / "lean" / "lean.h").is_file():
        raise RuntimeError("The native accelerator needs the headers in the complete Lean distribution. "
                           "The --interpreter option uses the Lean installation without these headers.")
    cc = os.environ.get("CC", "cc")
    native = work / "compiled-lean"
    native.mkdir(exist_ok=True)
    graph = dependencies(work, ["FastTwinNum", "FastBanks"])
    def object_file(name):
        src = work / (name + ".lean")
        obj = native / (name + ".o")
        c_source = native / (name + ".c")
        if obj.is_file() and obj.stat().st_mtime_ns >= max(
                src.stat().st_mtime_ns, (work / (name + ".olean")).stat().st_mtime_ns):
            return obj
        call([lean, "-s", "65536", "-c", str(c_source), str(src)], work, env, native / (name + ".lean.log"))
        call([cc, "-O3", "-fPIC", "-I", str(inc), "-c", str(c_source), "-o", str(obj)],
             work, env, native / (name + ".cc.log"))
        return obj
    with ThreadPoolExecutor(workers) as pool:
        objects = list(pool.map(object_file, sorted(graph)))
    mac = sys.platform == "darwin"
    artifact = native / ("six-proof.dylib" if mac else "six-proof.so")
    if not artifact.is_file() or any(p.stat().st_mtime_ns > artifact.stat().st_mtime_ns for p in objects):
        call([cc, "-dynamiclib" if mac else "-shared", "-o", str(artifact), *map(str, objects),
              "-L", str(lib), "-Wl,-rpath," + str(lib), "-lleanshared"], work, env, native / "link.log")
    return artifact


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--work-dir", type=Path, help="Keep generated sources, per-module logs and checked objects here")
    parser.add_argument("--interpreter", action="store_true", help="Run finite decisions without a shared-library accelerator")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("workers must be positive")
    lean = shutil.which(args.lean)
    if not lean:
        parser.error("Lean 4.14.0 executable required")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"version 4\.14\.0\b", version):
        parser.error(f"expected Lean 4.14.0, found {version}")
    temp = tempfile.TemporaryDirectory(prefix="ternary-optimum-") if args.work_dir is None else None
    work = Path(temp.name if temp else args.work_dir).resolve()
    if work in {SOURCE, BASE, RESEARCH}:
        parser.error("the intermediate directory must differ from the source directory")
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(work))
    prepare_base(work, lean, env, version)
    prepare(work, os.environ.get("CXX", "c++"), env)
    build_modules(work, ["FastBanks", "FastTwinNum"], lean, env, args.workers)
    library = None if args.interpreter else compiled_library(work, lean, env, args.workers)
    build_modules(work, ["SearchControls", FINAL], lean, env, args.workers, library)
    log = (work / (FINAL + ".log")).read_text()
    reports = re.findall(r"'TernaryEdit35\.([a-z_]+)' depends on axioms:\s*\[([^\]]+)\]", log)
    audited = {name: {word.strip() for word in facts.split(",")} for name, facts in reports}
    for name in ("six_ternary_edit_optimum", "six_edit_distance_optimum", "seven_edit_upper", "eight_edit_upper"):
        if audited.get(name) != AXIOMS:
            raise RuntimeError(f"Unexpected axiom report for {name}.\n{log}")
    result = {"lean": version, "theorem": "TernaryEdit35.six_ternary_edit_optimum",
              "axioms": sorted(AXIOMS), "maximum_size": 35}
    same_write(work / "optimality-result.json", (json.dumps(result, indent=2) + "\n").encode())
    print(log.strip())
    if temp:
        temp.cleanup()


if __name__ == "__main__":
    main()
