"""Build the original checked, Rust and Clang++ prepared string programs."""
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.prepared_strings import width
from benchmarks.studies.stdlib.text_program import build_issuer, compile_program, source_snapshot
from benchmarks.toolchain_sources import issuer_lock

with gzip.open(HERE / "profiles.json.gz", "rt") as stream:
    DATA = json.load(stream)


def source(args, pin):
    paths = ["core/std", "core/bench/utf8-owned-bytes", "core/bench/utf8-mutate"]
    return source_snapshot(args.repo, args.cache / "inputs", pin, DATA["sources"][pin], paths, HERE)


def program(args, versions, name):
    spec = DATA["actors"][name]
    target = args.cache / "actors" / name
    inputs = {"actor": spec, "tools": versions}
    with issuer_lock(target):
        receipt = target / "build.json"
        if receipt.is_file() and json.loads(receipt.read_text()) == inputs:
            return target / "run"
        core = build_issuer(args.repo, args.cache, spec["issuer"], args.lake) if spec.get("issuer") else None
        subject = source(args, spec["source"]) / "bench"
        harness = source(args, spec["harness"]) / "bench"
        baseline = source(args, spec["baseline"]) / "std/utf8.vive" if spec.get("baseline") else None
        transform = None
        if "width_words" in spec:
            transform = partial(width.apply, group=spec["width_words"])
        target.mkdir(parents=True, exist_ok=True)
        compile_program(target, spec["kind"], subject, harness, core, cc=args.cc, cxx=args.cxx,
                        rustc=args.rustc, previous_utf8=baseline, transform=transform,
                        rust_source_path=spec["rust_source_path"])
        receipt.write_text(json.dumps(inputs, indent=2) + "\n")
    return target / "run"


def products(args, names):
    args.cache = args.cache.resolve()
    versions = {tool: subprocess.check_output([getattr(args, tool), "--version"], text=True).splitlines()[0]
                for tool in ("cc", "cxx", "rustc")}
    with ThreadPoolExecutor(max_workers=args.build_jobs) as pool:
        return dict(zip(names, pool.map(partial(program, args, versions), names), strict=True))


def options(parser):
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_REPO", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_PREPARED_STRINGS_CACHE", ".research-cache/benchmarks/prepared-strings")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--build-jobs", type=int, default=2)
