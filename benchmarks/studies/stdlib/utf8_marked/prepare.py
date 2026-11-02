"""Build the original UTF-8 measurement programs from frozen Core and driver sources."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO))
from benchmarks.studies.stdlib.text_program import compile_program
DATA = json.loads((HERE / "profiles.json").read_text())


def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs)


def archive(repo, revision, paths, destination):
    destination.mkdir(parents=True)
    with tempfile.TemporaryFile() as payload:
        subprocess.run(["git", "-C", repo, "archive", revision, "--", *paths], stdout=payload, check=True)
        payload.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", destination], stdin=payload, check=True)


def issuer(args, revision):
    target = args.cache / "issuers" / revision
    if not (target / "core/.lake/build/bin/nativeC").is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "source"
            archive(args.repo, revision, ["core"], tree)
            subprocess.run([args.lake, "build", "nativeC"], cwd=tree / "core", check=True)
            tree.rename(target)
    return target / "core"


def sources(args, actor):
    revision = actor["source"]
    target = args.cache / "inputs" / revision
    if not target.is_dir():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "source"
            paths = ["core/std", "core/bench/utf8-owned-bytes"]
            if actor["kind"] != "owner":
                paths.append("core/bench/utf8-mutate")
            archive(args.repo, revision, paths, tree)
            tree.rename(target)
    return target / "core/bench"


def build_actor(args, name, actor, versions, core):
    bench = sources(args, actor)
    target = args.cache / "actors" / name
    target.mkdir(parents=True, exist_ok=True)
    receipt = target / "build.json"
    inputs = {"actor": actor, "tools": versions}
    products = [target / "run"]
    if actor["kind"] == "owner":
        products.append(target / "check_owned")
    if receipt.is_file() and json.loads(receipt.read_text()) == inputs and all(p.is_file() for p in products):
        return target / "run"

    compile_program(target, actor["kind"], bench, bench, core, cc=args.cc, cxx=args.cxx, rustc=args.rustc,
                    previous_utf8=core / "std/utf8.vive",
                    owner_check=HERE / "check_owned.rs" if actor["kind"] == "owner" else None)
    receipt.write_text(json.dumps(inputs, indent=2) + "\n")
    return target / "run"


def options(parser):
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_UTF8_MARKED_CACHE", ".research-cache/benchmarks/utf8-marked")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--build-jobs", type=int, default=3, help="concurrent frozen compiler builds")


def prepare(args, names):
    args.cache = args.cache.resolve()
    versions = {name: output([getattr(args, name), "--version"]).splitlines()[0]
                for name in ("cc", "cxx", "rustc")}
    actors = {name: DATA["actors"][name] for name in sorted(names)}
    pins = sorted({actor["issuer"] for actor in actors.values()})
    with ThreadPoolExecutor(max_workers=args.build_jobs) as pool:
        cores = dict(zip(pins, pool.map(partial(issuer, args), pins), strict=True))
    return {name: build_actor(args, name, actor, versions, cores[actor["issuer"]])
            for name, actor in actors.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--actor", action="append", choices=DATA["actors"])
    args = parser.parse_args()
    for name, executable in prepare(args, args.actor or DATA["actors"]).items():
        print(name, executable)
