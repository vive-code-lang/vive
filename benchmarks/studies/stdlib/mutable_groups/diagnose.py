"""Replay three checked word-visitor changes against the original emitted C and Rust tape."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import HERE, JOINED, ROOT, build, call, compiler, inputs
from run import count, rows

CHANGES = ("hoisted-view", "combined-pair-bounds", "checked-group")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/mutable-groups")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    cache = args.cache.resolve()
    base = build(cache, JOINED, args.cc, args.rustc, args.lake).parent
    source = inputs(cache, JOINED) / "bench/slice-split/mutable/measure.rs"
    issuer, _ = compiler(cache, args.lake)
    dest = cache / "diagnostics"
    raw = dest / "raw"
    raw.mkdir(parents=True, exist_ok=True)
    jobs = []
    for name in (*CHANGES, "all-three"):
        folder = dest / name
        folder.mkdir(exist_ok=True)
        shutil.copyfile(base / "split.c", folder / "split.c")
        for patch in CHANGES if name == "all-three" else (name,):
            call(["patch", "--quiet", "-p1", "-i", HERE / "diagnostics" / (patch + ".patch")], cwd=folder)
        call([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", issuer / "runtime", "-c",
              folder / "split.c", "-o", folder / "split.o"])
        call(["ar", "rcs", folder / "libsplit.a", folder / "split.o", base / "meter.o"])
        call([args.rustc, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
              source, "-L", folder, "-l", "static=split", "-o", folder / "client"])
        jobs.extend((name, values, "vive", folder / "client", raw)
                    for stage, values in rows("groups", True) if stage == JOINED)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        result = list(pool.map(count, jobs))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    for row in result:
        if (row["n"], row["mask"], row["kind"], row["alternate"]) == (65536, 0, 6, 0):
            print(row["stage"], row["Ir"], "original", row["original_Ir"])


if __name__ == "__main__":
    main()
