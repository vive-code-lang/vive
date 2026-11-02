"""Reissue the original UTF-8 borrowed and owned controls and physical clock placements."""
from functools import cache
from pathlib import Path
import argparse
import json
import os
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

SOURCE = "97c0af5f5bd7eff596331c26c8a15936ff26afad"
ISSUERS = {"borrowed": "26c81bf25f8ca437271a144116630cd07861a054", "owned": "07792f6db13fe13dd6ad50cdb73853e8dcd395a9"}
CACHE = Path(os.environ.get("VIVE_UTF8_RANGE_CACHE", ROOT / ".research-cache/benchmarks/utf8-ranges"))
REPO = Path(os.environ.get("VIVE_BENCH_REPO", ROOT))


@cache
def producer():
    return runpy.run_path(str(ROOT / "core/bench/utf8-view/cost.py"))


def sources(repo, cache_dir):
    directory = cache_dir / "range-source"
    with issuer_lock(directory):
        if not directory.is_dir():
            with tempfile.TemporaryDirectory(dir=cache_dir) as temporary:
                tree = Path(temporary) / "source"
                archive(repo, SOURCE, ["core/std", "core/bench/utf8-borrow", "core/bench/utf8-view",
                                       "core/bench/slice-match/query-only/Worker.lean"], tree)
                tree.rename(directory)
    return directory


def markers(repo, cache_dir, mode):
    destination = cache_dir / "markers" / mode
    with issuer_lock(destination):
        if (destination / "build.json").is_file():
            return destination
        core = prepare_core(repo, cache_dir, ISSUERS[mode])
        with issuer_lock(core.parent):
            if not all((core / ".lake/build/bin" / name).is_file() for name in ("nativeC", "vive")):
                subprocess.run([os.environ.get("LAKE", "lake"), "build", "nativeC", "vive"], cwd=core, check=True)
        tree = sources(repo, cache_dir)
        borrowed = tree / "core/bench/utf8-borrow/ranges.vive" if mode == "borrowed" else None
        os.environ.setdefault("RUSTC", "rustc")
        with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
            product = Path(temporary) / "programs"
            info = producer()["build"](core, product, fixture=tree / "core/bench/utf8-view", borrowed=borrowed)
            (product / "build.json").write_text(json.dumps(info | {"source": SOURCE, "issuer": ISSUERS[mode]},
                                                           indent=2) + "\n")
            product.rename(destination)
    return destination


def clocks(repo, cache_dir):
    destination = cache_dir / "clocks"
    with issuer_lock(destination):
        if (destination / "build.json").is_file():
            return destination
        raw, owned = (markers(repo, cache_dir, mode) for mode in ISSUERS)
        cc, cxx = os.environ.get("CC", "clang-18"), os.environ.get("CXX", "clang++-18")
        with tempfile.TemporaryDirectory(dir=cache_dir) as temporary:
            product = Path(temporary) / "programs"
            product.mkdir()
            driver, spacing = product / "clock.o", product / "spacing.o"
            subprocess.run([cc, "-O3", "-march=x86-64-v3", "-std=c11", "-c", HERE / "clock.c", "-o", driver], check=True)
            source = product / "spacing.S"
            source.write_text(".text\n.p2align 4\n.fill 32,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
            subprocess.run([cc, "-c", source, "-o", spacing], check=True)
            roles = {"raw": (cc, raw / "vive.o", []), "owned": (cc, owned / "vive.o", []),
                     "rust": (cc, raw / "stock.a", ["-ldl", "-lm", "-lpthread"]), "icu": (cxx, raw / "icu.o", [])}
            for name, (linker, body, libs) in roles.items():
                path = product / name
                path.mkdir()
                for layout, objects in (("clock-first", [driver, body]), ("clock-padded", [driver, spacing, body])):
                    subprocess.run([linker, *objects, *libs, "-o", path / layout], check=True)
            (product / "build.json").write_text(json.dumps({"source": SOURCE, "issuers": ISSUERS,
                                                            "padding_bytes": 32}, indent=2) + "\n")
            product.rename(destination)
    return destination


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=CACHE)
    args = parser.parse_args()
    print(clocks(args.repo.resolve(), args.cache.resolve()))
