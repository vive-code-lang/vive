#!/usr/bin/env python3
"""Build the Rust DiskANN query client with its original and checked PQ implementations."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream import RUST, application

SOURCE = json.loads((HERE / "sources.json").read_text())
TABLE = ["reader", "score", "table", "table-selected"]
HAND = ["reader", "score", "table", "hand-table", "hand-wide"]
ROLES = {
    "stock": ([], [], None),
    "manual-rust": (HAND, ["manual-rust-table"], None),
    "manual-cpp": (HAND, ["manual-cpp-table"], None),
    "before": (TABLE, ["vive-pq-table"], "before"),
    "after": (TABLE, ["vive-pq-table"], "after"),
    "before-distance": (["reader", "score"], ["vive-pq-distance"], "before"),
    "after-distance": (["reader", "score"], ["vive-pq-distance"], "after"),
}
PATHS = sorted({p for phase in SOURCE["phases"].values() for p in phase["paths"]})


def issuer(core, label):
    if core is None:
        raise ValueError(f"supply --{label}-core with the built nativeC issuer")
    core = core.resolve()
    marker = core.parent / "revision"
    revision = (marker.read_text().strip() if marker.is_file() else
                subprocess.check_output(["git", "-C", core, "rev-parse", "HEAD"], text=True).strip())
    if revision != SOURCE["frozen_compilers"][label]:
        raise ValueError(f"{label} Core is {revision}, expected {SOURCE['frozen_compilers'][label]}")
    return core, revision


def stage(pristine, target, role):
    if not target.is_dir():
        shutil.copytree(pristine, target)
    for relative in PATHS:
        original, current = pristine / relative, target / relative
        if original.is_file():
            shutil.copyfile(original, current)
        else:
            current.unlink(missing_ok=True)
    phases, features, compiler = ROLES[role]
    for phase in phases:
        subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "source" / (phase + ".patch")],
                       cwd=target, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(target.parent)), check=True)
    if compiler == "after":
        quantize = target / "crates/db/src/index/vector/quantize"
        for feature in features:
            unit = quantize / (feature.removeprefix("vive-").replace("-", "_") + ".vive")
            unit.write_bytes(unit.read_bytes().removeprefix(b"import storage\n"))
    example = target / "crates/db/examples/vive_diskann.rs"
    example.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "source/search.rs", example)
    return SOURCE["phases"][phases[-1]]["commit"] if phases else RUST


def build(args):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    pristine = application(cache, args.rust_repo, args.rust_archive)
    target = (args.target_dir or cache / "target").resolve()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), RUSTUP_TOOLCHAIN=args.toolchain,
               CC=args.cc, CXX=args.cxx)
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home.resolve())
    receipt = {"rust_base": RUST, "products": {}}
    for role in args.arm or ROLES:
        source = cache / "sources" / role if args.sources_only else cache / "application"
        revision = stage(pristine, source, role)
        _, features, compiler = ROLES[role]
        record = {"rust_source": revision, "features": ["native", *features]}
        receipt["products"][role] = record
        if args.sources_only:
            record["source"] = str(source)
            continue
        environment = env.copy()
        if compiler:
            core, actual = issuer(getattr(args, compiler + "_core"), compiler)
            environment.update(VIVE_CORE=str(core), VIVE_NATIVE_C=str(core / ".lake/build/bin/nativeC"))
            record["core_revision"] = actual
        command = [args.cargo, "build", "--locked", "--release", "--jobs", str(args.jobs), "-p", "db",
                   "--example", "vive_diskann", "--no-default-features", "--features",
                   ",".join(record["features"])]
        if args.offline:
            command.append("--offline")
        product = cache / "products" / role
        product.mkdir(parents=True, exist_ok=True)
        started = time.monotonic()
        with (product / "build.log").open("w") as log:
            subprocess.run(command, cwd=source, env=environment, stdout=log, stderr=subprocess.STDOUT, check=True)
        shutil.copy2(target / "release/examples/vive_diskann", product / "search")
        record.update(binary=str(product / "search"), bytes=(product / "search").stat().st_size,
                      build_seconds=time.monotonic() - started)
    if not args.sources_only:
        receipt.update(rustc=subprocess.check_output(["rustc", "--version"], env=env, text=True).strip(),
                       cc=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0])
    return receipt


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(".research-cache/benchmarks/defradb-services/diskann"))
    upstream = p.add_mutually_exclusive_group()
    upstream.add_argument("--rust-repo", type=Path)
    upstream.add_argument("--rust-archive", type=Path, help="the pinned upstream GitHub tarball")
    p.add_argument("--arm", choices=ROLES, action="append")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--cargo-home", type=Path)
    p.add_argument("--target-dir", type=Path)
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--toolchain", default="1.99.1")
    p.add_argument("--cc", default="clang")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--offline", action="store_true")
    p.add_argument("--sources-only", action="store_true")
    args = p.parse_args()
    report = json.dumps(build(args), indent=2) + "\n"
    (args.cache / ("sources.json" if args.sources_only else "setup.json")).write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
