"""Build ordered tree iterator and projection programs with their marked Rust and Clang++ controls."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import gzip
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.ordered_forwarding import prepare as forwarding
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

SOURCES = json.loads((HERE / "sources.json").read_text())
with gzip.open(HERE / "originals.json.gz", "rt") as stream:
    ORIGINAL = json.load(stream)
with gzip.open(HERE / "ordinary.json.gz", "rt") as stream:
    ORDINARY = json.load(stream)
CACHE = Path(os.environ.get("VIVE_ORDERED_MARKS_CACHE", ROOT / ".research-cache/benchmarks/ordered-projection-marks"))
REPO = Path(os.environ.get("VIVE_BENCH_REPO", ROOT))
CFLAGS = forwarding.CFLAGS


def patch(directory, filename, *options):
    subprocess.run(["git", "apply", *options, HERE / filename], cwd=directory, check=True,
                   env=os.environ | {"GIT_CEILING_DIRECTORIES": str(directory.parent)})


def library(repo, cache, name):
    recipe = SOURCES["libraries"][name]
    if "forwarding" in recipe:
        with issuer_lock(cache / "sources" / name):
            return forwarding.library(repo, cache, recipe["forwarding"])
    destination = cache / "marked-sources" / name
    with issuer_lock(destination):
        if destination.is_dir():
            return destination
        destination.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
            tree = Path(temporary) / "source"
            if "parent" in recipe:
                shutil.copytree(library(repo, cache, recipe["parent"]), tree)
                patch(tree, recipe["patch"])
            else:
                archive(repo, recipe["revision"], ["core/std", "core/bench/btree-iteration"], tree)
            tree.rename(destination)
    return destination


def compiler(repo, cache, name):
    lake = os.environ.get("LAKE", "lake")
    if name in forwarding.SOURCES["issuers"]:
        return forwarding.issuer(repo, cache, name, lake)
    revision = SOURCES["libraries"]["base"]["revision"] if name == "base" else name
    core = prepare_core(repo, cache, revision)
    with issuer_lock(core.parent):
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
    return core


def whole_program(role, projection, tree, core, directory, output, cc, rust):
    fixture = tree / "core/bench/btree-iteration"
    flags = [*CFLAGS, "-DTREE_INSTRUCTIONS"]
    if role == "rust":
        stock = directory / "libtree.a"
        subprocess.run([rust, "--crate-type=staticlib", "--edition=2021", "-O", "-C", "target-cpu=x86-64-v3",
                        fixture / "cost.rs", "-o", stock], check=True)
        offset = ["-DTREE_RUST_OFFSET=2"] if projection == "both" else []
        inputs = ["-DTREE_STOCK", *offset, fixture / "caller.c", stock, "-lpthread", "-ldl", "-lm"]
    else:
        if projection == "both":
            units = [forwarding.emit_projection(core, tree, directory, kind) for kind in ("keys", "values")]
        else:
            units = []
            for kind in ("map", "set"):
                entry = kind + "_trace"
                unit = directory / (entry + ".c")
                with unit.open("w") as generated:
                    subprocess.run([core / ".lake/build/bin/nativeC", "export", fixture / (kind + ".vive"),
                                    entry, "vive_" + entry], stdout=generated, check=True)
                units.append(unit)
        inputs = ["-I", core / "runtime", *units, fixture / "caller.c"]
    subprocess.run([cc, *flags, *inputs, "-o", output], check=True)


def phase_program(recipe, tree, core, directory, output, cc, cxx, rust):
    role, kind = recipe["role"], recipe["projection"]
    driver = directory / "driver.o"
    subprocess.run([cc, *CFLAGS, "-c", HERE / "phase_driver.c", "-o", driver], check=True)
    if role == "cpp":
        body = forwarding.cpp_control(directory, kind, cxx)
        link, libs = [cxx, "-stdlib=libstdc++"], []
    else:
        if role == "rust":
            body = forwarding.rust_control(tree, directory, kind, rust)
        else:
            unit = forwarding.emit_projection(core, tree, directory, kind)
            if recipe.get("manual_field_forwarding"):
                patch(directory, "manual-forwarding.patch", "--include=" + unit.name)
            body = forwarding.compile_adapter(core, directory, kind, unit, cc)
        link, libs = [cc], ["-ldl", "-lpthread", "-lm"]
    subprocess.run([*link, driver, body, *libs, "-o", output], check=True)


def actor(repo, cache, name):
    recipe = SOURCES["actors"][name]
    directory = cache / "marked-actors" / name
    program = directory / "program"
    with issuer_lock(directory):
        if program.is_file():
            return program
        directory.mkdir(parents=True, exist_ok=True)
        cc, cxx = os.environ.get("CC", "clang-18"), os.environ.get("CXX", "clang++-18")
        rust = os.environ.get("RUSTC", "rustc")
        role = recipe["role"]
        if role == "rust":
            version = subprocess.check_output([rust, "--version"], text=True).strip()
            if not version.startswith("rustc 1.88.0 "):
                raise ValueError(f"the original ordered iterators use Rust 1.88.0, found {version}")
        tree = library(repo, cache, recipe["library"]) if role != "cpp" else None
        core = compiler(repo, cache, recipe["issuer"]) if role == "vive" else None
        temporary = directory / "program.tmp"
        if recipe["projection"] in ("both", "map-set"):
            whole_program(role, recipe["projection"], tree, core, directory, temporary, cc, rust)
        else:
            phase_program(recipe, tree, core, directory, temporary, cc, cxx, rust)
        temporary.replace(program)
    return program


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--scope", choices=("projections", "map-set", "all"), default="projections")
    args = parser.parse_args()
    names = [name for name, recipe in SOURCES["actors"].items()
             if args.scope == "all" or (recipe["projection"] == "map-set") == (args.scope == "map-set")]
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        programs = list(workers.map(lambda name: actor(args.repo.resolve(), args.cache.resolve(), name),
                                    names))
    print(f"{len(programs)} ordered tree programs in {args.cache.resolve()}")
