#!/usr/bin/env python3
"""Reissue and instrument the two checked FIFO representations at their recorded source."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

SOURCE = "c46416acb346f0717d95184a37c3f797a3c93acd"
RESULT = "6e48d320dc2bc939cf5206d856091165f965b22d"
BENCH = Path("core/bench/compare-fifo")
KINDS = ("fifo_words", "fifo_owners")
ARMS = ("vive", "ring")


def directory(cache):
    return cache.resolve() / "historical" / "fifo-capacity"


def sources(repo, base):
    target = base / "input"
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=base) as temporary:
                tree = Path(temporary) / "source"
                tree.mkdir()
                archive(repo, SOURCE, ["LICENSE", "NOTICE", "core/runtime", "core/bench/lifecycles.py",
                                       "core/bench/algorithms/measure.py",
                                       *[str(BENCH / n) for n in ("capacity.py", "capacity_trace.h", "measure.py")]], tree)
                for name in (*KINDS, "deque-api"):
                    restore_program(repo, SOURCE, str(BENCH / (name + ".vive")), tree)
                archive(repo, RESULT, [str(BENCH / "results/capacity-dispatch.jsonl.gz"),
                                       str(BENCH / "results/capacity"),
                                       *[str(BENCH / "results/sources" / (kind + "-" + arm + ".c"))
                                         for kind in KINDS for arm in ("fifo", "ring")]], tree)
                tree.rename(target)
    return target


def build(args, source, core, target):
    native = core / ".lake/build/bin/nativeC"
    with issuer_lock(core.parent):
        if not native.is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    with issuer_lock(target):
        if target.is_dir():
            return
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            work = Path(temporary)
            products = work / "products"
            products.mkdir()
            ring = work / "ring"
            shutil.copytree(source / "core/std", ring / "core/std")
            (ring / BENCH).mkdir(parents=True)
            for name in (*KINDS, "pattern"):
                shutil.copy2(source / BENCH / (name + ".vive"), ring / BENCH / (name + ".vive"))
            shutil.copy2(source / BENCH / "deque-api.vive", ring / BENCH / "api.vive")
            results = source / BENCH / "results"
            exported = {}
            for kind in KINDS:
                dest = products / "exports" / kind
                dest.mkdir(parents=True)
                for arm, root, filename in (("fifo", source, kind + ".c"), ("ring", ring, "ring.c")):
                    unit = dest / filename
                    with unit.open("wb") as output:
                        subprocess.run([native, "export", root / BENCH / (kind + ".vive"), kind + "_run", "vive_" + kind],
                                       stdout=output, check=True)
                    saved = results / "sources" / (kind + "-" + arm + ".c")
                    exported[kind + "-" + arm] = unit.read_bytes() == saved.read_bytes()
            measured = products / "measured"
            subprocess.run([sys.executable, source / BENCH / "capacity.py", products / "exports", measured],
                           env=os.environ | {"CC": args.cc}, check=True)
            instrumented = {kind + "-" + arm: (measured / (kind + "-" + arm + ".c")).read_bytes()
                            == (results / "capacity" / (kind + "-" + arm + ".c")).read_bytes()
                            for kind in KINDS for arm in ARMS}
            if (measured / "capacities.tsv").read_bytes() != (results / "capacity/capacities.tsv").read_bytes():
                raise ValueError("The source-built capacity table differs from the recorded 160 rows.")
            receipt = dict(source=SOURCE, issuer=SOURCE, table=RESULT, uninstrumented_C_byte_equal=exported,
                           instrumented_C_byte_equal=instrumented, table_byte_equal=True,
                           cc=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0])
            (products / "products.json").write_text(json.dumps(receipt, indent=2) + "\n")
            products.rename(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    base = directory(args.cache)
    source = sources(args.repo, base)
    core = prepare_core(args.repo, args.cache.resolve(), SOURCE)
    if not args.stage_only:
        build(args, source, core, base / "products")
    print(base)


if __name__ == "__main__":
    main()
