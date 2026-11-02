#!/usr/bin/env python3
"""Build the original ordered-retain and stable-sort clients and compiler treatments."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile
import re
import fcntl
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import cache

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"


@cache
def read(name):
    with gzip.open(HERE / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def stage_issuer(repo, folder, pin, recipes):
    folder.mkdir(parents=True, exist_ok=True)
    marker = folder / "source-revision"
    if marker.is_file() and marker.read_text().strip() == pin:
        return folder / "core"
    spec = recipes.get(pin, {"base": pin, "paths": ["core"]})
    paths = subprocess.check_output(["git", "-C", repo, "ls-tree", "--name-only", spec["base"], *spec["paths"]], text=True).splitlines()
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", repo, "archive", spec["base"], *paths], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", folder], stdin=archive, check=True)
    if patch := spec.get("patch"):
        subprocess.run(["git", "apply", "--whitespace=nowarn", "-"], cwd=folder, input=patch.encode(), check=True,
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(folder.parent.resolve())})
    marker.write_text(pin + "\n")
    return folder / "core"


def stage_sources(folder, specification, blobs, unified):
    for name, blob in specification["files"].items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        text = blobs[blob]
        if unified and path.suffix == ".vive":
            text = re.sub(r"^import storage\s*\n", "", text, flags=re.M)
        path.write_text(text)
    return folder / "core/bench" / specification["family"]


def producer_source(fixture, specification, revision, core, unified, counter_profiles):
    program = (fixture / "perf.py").read_text()
    # The original receiver recorded its three Git revisions by running git on the
    # developer checkout. These public snapshots store the three exact revisions.
    values = {"here": specification["fixture"], "library": specification["source"], "issuer": revision}
    for name, pin in values.items():
        for quote in ("'", '"'):
            args = ",".join(quote + arg + quote for arg in ("rev-parse", "HEAD"))
            call = f"run([{quote}git{quote},{quote}-C{quote},{name},{args}]).strip()"
            program = program.replace(call, repr(pin))
    if unified:
        program = program.replace("import storage\\nimport ", "import ")
    if not (core / ".lake/build/bin/vive").is_file():
        program = program.replace("    run([bins/'vive','check',source])\n", "")
        program = program.replace('front=run([bins/"vive","check",source]).strip()', 'front="nativeC checked export"')
    if not counter_profiles and 'with (out/"instructions.tsv")' in program:
        start = program.index('with (out/"instructions.tsv")')
        stop = program.index('\nconfig=', start)
        program = program[:start] + program[stop:]
    return program


def build_products(args, family, role):
    graphs = read("source-graphs")
    program_role = "previous" if role == "previous" else "candidate"
    spec = graphs["roles"][family + "/" + program_role]
    shipping = role in ("before", "after")
    revision = (BEFORE if role == "before" else AFTER) if shipping else spec["issuer"]
    given = getattr(args, role + "_core", None)
    core = given.resolve() if given else args.cache / "issuers" / revision / "core"
    if not (core / ".lake/build/bin/nativeC").is_file():
        issuers = args.cache / "issuers"
        issuers.mkdir(parents=True, exist_ok=True)
        with (issuers / (revision + ".lock")).open("a") as issuer_lock:
            fcntl.flock(issuer_lock, fcntl.LOCK_EX)
            if not (core / ".lake/build/bin/nativeC").is_file():
                core = stage_issuer(args.repo, issuers / revision, revision, read("issuer-patches"))
                subprocess.run([args.lake, "build", "nativeC", "vive"], cwd=core, check=True)
    build_source_products(args, family, role, spec, graphs["git_blobs"], revision, core, unified=role == "after")


def build_source_products(args, family, role, spec, blobs, revision, core, *, unified):
    """Build a named original client with an explicitly selected source graph and issuer."""
    destination = "counter-products" if args.counter_profiles else "products"
    dest = args.cache / destination / family / role
    if (dest / "subjects.json").is_file():
        return dest
    source = args.cache / "graphs" / family / role
    dest.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ | {"CC": args.cc, "CXX": args.cxx, "RUSTC": args.rustc, "VIVE_STDLIB": str(source / "core/std")}
    lock = dest.parent / (role + ".lock")
    with lock.open("a") as locked:
        fcntl.flock(locked, fcntl.LOCK_EX)
        if (dest / "subjects.json").is_file():
            return dest
        fixture = stage_sources(source, spec, blobs, unified)
        launcher = fixture / "prepare_campaign.py"
        launcher.write_text(producer_source(fixture, spec, revision, core, unified, args.counter_profiles))
        with tempfile.TemporaryDirectory(prefix=role + "-", dir=dest.parent) as scratch:
            temporary = Path(scratch) / "output"
            argv = [sys.executable, launcher, core, temporary]
            if family.startswith("stable-"):
                argv.append(source / "core")
            subprocess.run(argv, env=env, check=True)
            for file in temporary.glob("*.json"):
                file.write_text(file.read_text().replace(str(temporary), str(dest)))
            if dest.exists():
                # A failed older build can leave an incomplete output directory.
                shutil.rmtree(dest)
            temporary.rename(dest)
    return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--stage-issuers", action="store_true")
    parser.add_argument("--build-issuers", action="store_true")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--family", choices=tuple(sorted({k.split("/")[0] for k in read("source-graphs")["roles"]})), action="append")
    parser.add_argument("--role", choices=("candidate","previous","before","after"), action="append")
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--counter-profiles", action="store_true", help="also run the producer's original retain Callgrind profiles")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    recipes = read("issuer-patches")
    if args.stage_issuers or args.build_issuers:
        for pin in recipes:
            core = stage_issuer(args.repo, args.cache.resolve() / "issuers" / pin, pin, recipes)
            if args.build_issuers:
                subprocess.run([args.lake, "build", "nativeC", "vive"], cwd=core, check=True)
        return
    families = args.family or sorted({k.split("/")[0] for k in read("source-graphs")["roles"]})
    roles = args.role or ("candidate", "previous", "before", "after")
    jobs = [(family, role) for family in families for role in roles]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda job: build_products(args, *job), jobs))


if __name__ == "__main__":
    main()
