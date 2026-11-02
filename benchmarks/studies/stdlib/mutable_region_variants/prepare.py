"""Build the original mutable endpoint and fixed-chunk Callgrind programs."""
import argparse
from collections import defaultdict
import fcntl
import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.footprints.objects import git_files, issuer_source

SOURCES = json.loads((HERE / "sources.json").read_text())
FAMILIES = {"endpoint": ("slice-disjoint", "runner"), "fixed": ("slice-chunks/mutable", "client")}


def original(role):
    with gzip.open(HERE / "original.json.gz", "rt") as stream:
        return json.load(stream)[role]


def stage(role, repo, cache):
    spec = SOURCES[role]
    source = cache / "sources" / role
    if (source / "source.json").is_file():
        return source / "core"
    revisions = defaultdict(list)
    for path, revision in spec["files"].items():
        if revision == "retain":
            dest = source / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(HERE / "inputs" / role / path, dest)
        else:
            revisions[revision].append(path)
    for revision, paths in revisions.items():
        git_files(repo, revision, paths, source)
    (source / "source.json").write_text(json.dumps(spec, indent=2) + "\n")
    return source / "core"


def build(role, cache, repo, lake, cc, rustc, supplied):
    cache.mkdir(parents=True, exist_ok=True)
    src = stage(role, repo, cache)
    out = cache / "products" / role
    with (cache / (role + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (out / "qualification.json").is_file():
            return out / FAMILIES[role][1]
        core = supplied or issuer_source("mutable-regions", SOURCES[role]["issuer"], cache / "issuers", repo)
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
        folder = src / "bench" / FAMILIES[role][0]
        sys.path.insert(0, str(folder))
        spec = importlib.util.spec_from_file_location("original_mutable_profile", folder / "profile.py")
        operator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(operator)
        execute = operator.run

        def invoke(argv, *args, **kwargs):
            if list(map(str, argv)) == ["git", "-C", str(folder), "rev-parse", "HEAD"]:
                return SOURCES[role]["original"][0] + "\n"
            return execute(argv, *args, **kwargs)

        operator.run = invoke
        os.environ.update(CC=cc, RUSTC=rustc)
        out.parent.mkdir(parents=True, exist_ok=True)
        temporary = out.with_name(out.name + ".building")
        if temporary.exists():
            shutil.rmtree(temporary)
        operator.profile(core, temporary)
        fresh = json.loads((temporary / "qualification.json").read_text())
        if fresh["rows"] != original(role)["rows"]:
            raise ValueError("the original producer's instruction counts or parent digests differ")
        temporary.rename(out)
    return out / FAMILIES[role][1]


def options(p):
    p.add_argument("role", choices=FAMILIES)
    p.add_argument("--cache", type=Path, default=Path(".research-cache/bench-studies/mutable-region-variants"))
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--issuer-core", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "/usr/bin/clang-18"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default="lake")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    options(p)
    p.add_argument("--stage-only", action="store_true")
    args = p.parse_args()
    cache = args.cache.resolve()
    if args.stage_only:
        print(stage(args.role, args.repo.resolve(), cache))
    else:
        print(build(args.role, cache, args.repo.resolve(), args.lake, args.cc, args.rustc, args.issuer_core))
