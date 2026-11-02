"""Replay the six independent entry-emission and source-worker schedules."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import runpy
import shutil
import subprocess
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[4]
BASE = "9791ff06a823d48a2da45a1c500b3bc279f325f6"
SERIAL = "d802ce3bcede478f71d498c8041e8d10662a208d"
INNER = "1201910d9de0ae250e37224863713c586daa9d79"
APPLICATION = "00f9b0215ad8bffc90def27bb54fe9c3012fb82f"
STDLIB = "fc13a806f2e139e56b1dc24483f4a70fee47eedb"
FOCUSED = {"ports/ffmpeg/g711.vive", "ports/ffmpeg/wav_stream.vive",
           "ports/ffmpeg/qoi.vive", "ports/ffmpeg/transcode/driver.vive"}


def extract(repo, revision, directory, paths):
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", repo, "archive", revision, *paths], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-x", "-C", directory], stdin=archive, check=True)


def prepare(args, cache):
    src = cache / "build"
    extract(args.repo, BASE, src, ["core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/lakefile.toml",
                                   "core/lake-manifest.json", "core/lean-toolchain", "core/runtime", "core/std"])
    corpus = cache / "corpus"
    extract(args.repo, APPLICATION, corpus, ["ports/ffmpeg"])
    extract(args.repo, STDLIB, corpus, ["core/std", "core/runtime"])
    issuers = {}
    for name, revision, paths in (("reference", BASE, ()),
                                  ("serial", SERIAL, ("core/NativeMain.lean", "core/Vive/Values/CLI.lean")),
                                  ("inner", INNER, ("core/NativeMain.lean",))):
        for path in paths:
            (src / path).write_bytes(subprocess.check_output(["git", "-C", args.repo, "show", revision + ":" + path]))
        with (cache / (name + "-build.log")).open("w") as log:
            command = [args.lake, "build", "nativeC"]
            if subprocess.run(command, cwd=src / "core", stdout=log, stderr=subprocess.STDOUT).returncode:
                raise RuntimeError(f"{name} nativeC build failed; inspect {cache / (name + '-build.log')}")
        target = cache / ("nativeC-" + name)
        shutil.copy2(src / "core/.lake/build/bin/nativeC", target)
        issuers[name] = str(target)
    build = {"core_revision": BASE, "serial_frontend_revision": SERIAL, "concurrent_frontend_revision": INNER,
             "application_revision": APPLICATION, "stdlib_revision": STDLIB, "corpus": str(corpus), "issuers": issuers}
    (cache / "build.json").write_text(json.dumps(build, indent=2) + "\n")
    print(cache / "build.json")


def replay(args, cache, out):
    build = json.loads((cache / "build.json").read_text())
    corpus = Path(build["corpus"])
    workload = runpy.run_path(str(ROOT / "core/bench/multi-export/bench.py"))["workload"]
    singles, groups = workload(corpus)
    if not args.full:
        groups = {key: pairs for key, pairs in groups.items() if str(key[0].relative_to(corpus)) in FOCUSED}
        singles = [row for row in singles if str(row[0].relative_to(corpus)) in FOCUSED]
    expected = {}
    for source, proc, symbol, *grants in singles:
        expected[symbol + ".c"] = subprocess.check_output(
            [build["issuers"]["reference"], "export", source, proc, symbol, *grants])
    modes = [(kind, jobs) for jobs in (1, 2, 4) for kind in ("serial", "inner")]
    rows = []
    for block in range(1 if args.check_only else args.blocks):
        order = modes[:]
        random.Random(args.seed + block).shuffle(order)
        for position, (kind, jobs) in enumerate(order, 1):
            directory = out / f"block-{block + 1}-{kind}-{jobs}"
            directory.mkdir(parents=True, exist_ok=True)

            def emit(item):
                (source, grants), entries = item
                subprocess.run([build["issuers"][kind], "export-many", source, directory, *entries, *grants], check=True)

            start = perf_counter_ns()
            with ThreadPoolExecutor(max_workers=jobs) as pool:
                list(pool.map(emit, groups.items()))
            elapsed = perf_counter_ns() - start
            if {p.name: p.read_bytes() for p in directory.glob("*.c")} != expected:
                raise ValueError(f"{kind}/{jobs} output differs from the independent single-export compiler")
            row = {"block": block + 1, "position": position, "emitter": kind, "source_workers": jobs,
                   "identical_exports": len(expected)}
            if not args.check_only:
                row["elapsed_ns"] = elapsed
            rows.append(row)
    return {"study": "optimizer-export-schedules", "core_revision": BASE, "serial_frontend_revision": SERIAL,
            "concurrent_frontend_revision": INNER, "application_revision": APPLICATION, "stdlib_revision": STDLIB,
            "source_groups": len(groups), "exports": len(expected), "seed": args.seed,
            "source_modules": [str(source.relative_to(corpus)) for source, _ in groups],
            "declaring_module_grants": [[str(Path(g).relative_to(corpus)) for g in grants[1::2]] for _, grants in groups],
            "measurements": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=Path(os.getenv("VIVE_BENCH_SCHEDULE_CACHE",
                        ROOT / ".research-cache/benchmarks/export-schedules")))
    parser.add_argument("--prepare", action="store_true", help="build the three pinned nativeC products once")
    parser.add_argument("--repo", type=Path, default=ROOT, help="Vive Git object source for the build")
    parser.add_argument("--lake", default="lake", help="Lean 4.19.0 Lake executable")
    parser.add_argument("--full", action="store_true", help="select all 44 exports and 20 source/grant groups")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--blocks", type=int, default=1, help="six fresh schedule observations per block")
    parser.add_argument("--seed", type=int, default=20261026)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    cache = args.cache.resolve()
    if args.prepare:
        prepare(args, cache)
        return
    if not (cache / "build.json").is_file():
        parser.error(f"build the retained issuers once with --prepare --cache {cache}")
    if args.blocks < 1:
        parser.error("--blocks must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-export-schedules-") as temp:
        out = args.out.resolve() if args.out else Path(temp)
        out.mkdir(parents=True, exist_ok=True)
        report = json.dumps(replay(args, cache, out), indent=2) + "\n"
        if args.out:
            (out / "report.json").write_text(report)
        print(report, end="")


if __name__ == "__main__":
    main()
