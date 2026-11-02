"""Prepare the original checked list extractor, cursor, Rust and Clang++ executables."""
from functools import cache
from pathlib import Path
import argparse
import os
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

SOURCE = "1883e4d53ddb781b4eb1dc9e2d14bc4b311a2cc8"
ISSUER = "1edbd3ab4e2117a2836b126e53c66a97109a7179"


@cache
def producer():
    return runpy.run_path(str(ROOT / "core/bench/linked-extract/perf.py"))


def prepare(repo, cache_dir):
    out = cache_dir / "linked-extraction"
    with issuer_lock(out):
        if (out / "profile.json").is_file():
            return out
        core = prepare_core(repo, cache_dir, ISSUER)
        with issuer_lock(core.parent):
            if not all((core / ".lake/build/bin" / exe).is_file() for exe in ("vive", "nativeC")):
                subprocess.run([os.environ.get("LAKE", "lake"), "build", "vive", "nativeC"], cwd=core, check=True)
        library, previous = cache_dir / "extraction-source", cache_dir / "cursor-source"
        archive(repo, SOURCE, ["core/std", "core/bench/linked-extract"], library)
        archive(repo, ISSUER, ["core/std"], previous)
        os.environ.setdefault("RUSTC", "rustc")
        with tempfile.TemporaryDirectory(dir=cache_dir) as temporary:
            products = Path(temporary) / "programs"
            producer()["build"](core, previous / "core", products, source=library / "core/bench/linked-extract",
                                revisions=(SOURCE, ISSUER, ISSUER))
            for name in ("subjects", "bindings"):
                path = products / (name + ".json")
                path.write_text(path.read_text().replace(str(products), str(out)))
            # The two replayable Vive callers import the same libraries from their final location.
            for role, tree in (("extract", library), ("cursor", previous)):
                src = products / role / "caller.vive"
                old = os.path.relpath(tree / "core/std/linked_list.vive", products / role)
                new = os.path.relpath(tree / "core/std/linked_list.vive", out / role)
                src.write_text(src.read_text().replace(old, new))
            products.rename(out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_LINKED_EXTRACT_CACHE", ROOT / ".research-cache/benchmarks/linked-extract")))
    args = parser.parse_args()
    print(prepare(args.repo.resolve(), args.cache.resolve()))
