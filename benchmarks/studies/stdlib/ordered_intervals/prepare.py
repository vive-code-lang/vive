#!/usr/bin/env python3
"""Reissue the original word, owning-child and ordered-partition timing clients."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
from functools import cache
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.stable_retain.prepare import AFTER, BEFORE, stage_issuer


@cache
def read(name):
    with gzip.open(HERE / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def specification(family, role):
    checked = "vive" if role in ("candidate", "before", "after") else role
    graph = read("source-graphs")["roles"][family + "/" + checked]
    revision = {"before": BEFORE, "after": AFTER}.get(role, graph["issuer"])
    operation = "partition" if family.startswith("partition-") else "word" if family.startswith("reverse-words") else "descriptor"
    return graph, revision, operation


def product_dir(cache_dir, family, role):
    source, revision, operation = specification(family, role)
    return cache_dir / "products" / operation / source["source"] / revision


def adapt(script, source, issuer, frozen, has_frontend):
    for variable, pin in (("core", source), ("issuer", issuer)):
        call = r'run\(\[\s*"git"\s*,\s*"-C"\s*,\s*' + variable + r'\s*,\s*"rev-parse"\s*,\s*"HEAD"\s*\]\)\.strip\(\)'
        script = re.sub(call, repr(pin), script)
    if frozen:
        script = re.sub(r'core\s*/\s*"runtime"', 'issuer / "runtime"', script)
    if not has_frontend:
        script = re.sub(r'run\(\[\s*bins\s*/\s*"vive"\s*,\s*"check"\s*,\s*source\s*\]\)\.strip\(\)',
                        '"checked by nativeC export"', script)
    return script


def compiler(args, revision, supplied):
    if supplied:
        return supplied.resolve()
    issuers = args.cache / "issuers"
    issuers.mkdir(parents=True, exist_ok=True)
    core = issuers / revision / "core"
    with (issuers / (revision + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (core / ".lake/build/bin/nativeC").is_file():
            stage_issuer(args.repo, core.parent, revision, read("issuer-patches"))
            subprocess.run([args.lake, "build", "nativeC", "vive"], cwd=core, check=True)
    return core


def build(args, family, role, standard_library=None):
    spec, revision, operation = specification(family, role)
    dest = product_dir(args.cache, family, role)
    if (dest / "subjects.json").is_file():
        return
    frozen = role in ("before", "after")
    core = compiler(args, revision, getattr(args, role + "_core", None))
    dest.parent.mkdir(parents=True, exist_ok=True)
    with (dest.parent / (revision + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (dest / "subjects.json").is_file():
            return
        with tempfile.TemporaryDirectory(prefix="stage-", dir=dest.parent) as tmp:
            base = Path(tmp) / "source"
            graphs = read("source-graphs")
            if standard_library:
                shutil.copytree(standard_library, base / "core/std")
            for filename, blob in spec["files"].items():
                if standard_library and filename.startswith("core/std/"):
                    continue
                file = base / filename
                file.parent.mkdir(parents=True, exist_ok=True)
                body = graphs["git_blobs"][blob]
                if role == "after" and file.suffix == ".vive":
                    body = re.sub(r"^import storage\s*\n", "", body, flags=re.M)
                if file.suffix == ".py":
                    body = adapt(body, spec["source"], revision, frozen, (core / ".lake/build/bin/vive").is_file())
                file.write_text(body)
            family_dir = base / spec["family"]
            runner = family_dir / ("split_perf.py" if operation == "partition" else "reverse_perf.py")
            output = Path(tmp) / "products"
            argv = [sys.executable, runner, core, output]
            if operation == "descriptor":
                argv.append("--match-owner-layout")
            env = os.environ | {"CC": args.cc, "CXX": args.cxx, "RUSTC": args.rustc,
                                "VIVE_STDLIB": str(base / "core/std")}
            subprocess.run(argv, env=env, check=True)
            for file in output.glob("*.json"):
                file.write_text(file.read_text().replace(str(output), str(dest)))
            output.rename(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--family", action="append", choices=tuple(read("originals")))
    parser.add_argument("--role", action="append", choices=("candidate","previous","rank","packed","linear","before","after"))
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    jobs = []
    for family in args.family or read("originals"):
        original = read("originals")[family]["roles"]
        roles = args.role or ["candidate", *(r for r in original if r != "vive"), "before", "after"]
        for role in roles:
            if role in ("candidate","before","after") or role in original:
                jobs.append((family, role))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda task: build(args, *task), jobs))


if __name__ == "__main__":
    main()
