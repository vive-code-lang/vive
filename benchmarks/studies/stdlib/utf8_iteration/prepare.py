"""Build the historical UTF-8 iterator source stages and matching Rust and ICU controls."""
import argparse
from functools import cache
import gzip
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core
from benchmarks.studies.stdlib.clock_layouts import link_layouts

with gzip.open(HERE / "originals.json.gz", "rt") as stream:
    ORIGINAL = json.load(stream)
CACHE = Path(os.environ.get("VIVE_UTF8_ITERATOR_CACHE", ROOT / ".research-cache/benchmarks/utf8-iteration"))
REPO = Path(os.environ.get("VIVE_BENCH_REPO", ROOT))


@cache
def producer():
    return runpy.run_path(str(ROOT / "core/bench/utf8-iter/cost.py"))


def programs(repo, cache_dir, treatment):
    role = ORIGINAL[treatment]
    target = cache_dir / "iterator-programs" / treatment
    with issuer_lock(target):
        if (target / "build.json").is_file():
            return target
        core = prepare_core(repo, cache_dir, role["issuer"])
        with issuer_lock(core.parent):
            if not (core / ".lake/build/bin/nativeC").is_file():
                subprocess.run([os.environ.get("LAKE", "lake"), "build", "nativeC"], cwd=core, check=True)
        source = cache_dir / "iterator-source" / treatment
        with issuer_lock(source):
            if not source.is_dir():
                with tempfile.TemporaryDirectory(dir=source.parent) as temp:
                    tree = Path(temp) / "tree"
                    archive(repo, role["source"], ["core/std", "core/bench/utf8-iter",
                                                   "core/bench/slice-match/query-only/Worker.lean"], tree)
                    tree.rename(source)
        with tempfile.TemporaryDirectory(dir=target.parent) as temp:
            out = Path(temp) / "programs"
            info = producer()["build"](core, out, fixture=source / "core/bench/utf8-iter")
            cc, cxx = os.environ.get("CC", "clang-18"), os.environ.get("CXX", "clang++-18")
            driver = out / "frames.o"
            subprocess.run([cc, "-std=c11", "-O3", "-c", HERE / "frames.c", "-o", driver], check=True)
            for name, linker, obj, libs in (("vive", cc, "vive.o", []), ("icu", cxx, "icu.o", []),
                                            ("rust", cc, "stock.a", ["-ldl", "-lm", "-lpthread"])):
                subprocess.run([linker, driver, out / obj, *libs, "-o", out / (name + "-frames")], check=True)
            (out / "build.json").write_text(json.dumps(info | {"source": role["source"], "issuer": role["issuer"]},
                                                       indent=2) + "\n")
            out.rename(target)
    return target


def clocks(repo, cache_dir):
    destination = cache_dir / "iterator-clocks"
    with issuer_lock(destination):
        if (destination / "build.json").is_file():
            return destination
        selected = programs(repo, cache_dir, "reverse-ascii")
        original = programs(repo, cache_dir, "original")
        cc, cxx = os.environ.get("CC", "clang-18"), os.environ.get("CXX", "clang++-18")
        roles = {"checked": (cc, selected / "vive.o", []), "original": (cc, original / "vive.o", []),
                 "rust": (cc, selected / "stock.a", ["-ldl", "-lm", "-lpthread"]),
                 "icu": (cxx, selected / "icu.o", [])}
        with tempfile.TemporaryDirectory(dir=cache_dir) as temp:
            out = Path(temp) / "programs"
            out.mkdir()
            link_layouts(out, HERE / "clock.c", roles, cc)
            (out / "build.json").write_text(json.dumps({"sources": {name: ORIGINAL[name]["source"]
                                                    for name in ("original", "reverse-ascii")},
                                                    "issuer": ORIGINAL["original"]["issuer"],
                                                    "padding_bytes": 32}, indent=2) + "\n")
            out.rename(destination)
    return destination


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--treatment", action="append", choices=ORIGINAL)
    parser.add_argument("--clocks", action="store_true", help="link the original four providers in both placements")
    args = parser.parse_args()
    if args.clocks:
        print(clocks(args.repo.resolve(), args.cache.resolve()))
    else:
        for name in args.treatment or ORIGINAL:
            print(programs(args.repo.resolve(), args.cache.resolve(), name))
