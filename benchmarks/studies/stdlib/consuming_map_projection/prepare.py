"""Build the historical checked consuming iterators and their Rust 1.88 clients."""
import argparse
from functools import cache
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.hash_projection import prepare as marked
from benchmarks.studies.stdlib.utf8_marked.prepare import issuer as public_issuer

clocks = marked.clocks
STOCK = ("hash-keys", "hash-values", "tree-keys", "tree-values")
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
FLAGS = ["-O3", "-march=x86-64-v3", "-std=c11"]


@cache
def data(name):
    with gzip.open(HERE / "inputs" / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def source_tree(args, stage):
    config = data("graphs")
    revision = config["stages"][stage]["source"]
    target = args.cache / "sources" / args.compiler / revision
    if target.is_dir():
        return target
    shared = clocks.data("source-graphs")["git_blobs"] | marked.read("source-graphs")["git_blobs"]
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        tree = Path(temp) / "tree"
        edits = []
        for name, blob in config["sources"][revision].items():
            patch = config["patches"].get(blob)
            clocks.put(tree, name, shared[patch["base"] if patch else blob])
            if patch:
                edits.append(patch["patch"])
        if edits:
            clocks.run(["git", "apply", "--whitespace=nowarn", "-"], cwd=tree, input="".join(edits).encode(),
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tree.parent.resolve())})
        for role in STOCK:
            clocks.put(tree / "clients", role + ".vive", (HERE / "inputs" / (role + ".vive")).read_text())
        if args.compiler == "after":
            # Unified Core supplies the storage built-ins without a source import.
            for path in tree.rglob("*.vive"):
                source = path.read_text()
                if "import storage\n" in source:
                    path.write_text(source.replace("import storage\n", ""))
        tree.rename(target)
    return target


def core(args, stage):
    if args.compiler in ("before", "after"):
        return args.core or public_issuer(args, BEFORE if args.compiler == "before" else AFTER)
    revision = data("graphs")["stages"][stage]["compiler"]
    return clocks.compiler(args, revision).parents[3]


def program(args, stage, kind, arm):
    source = source_tree(args, stage)
    dest = args.cache / "actors" / (args.compiler + "-" + stage if arm == "vive" else "rust") / kind
    exe = dest / arm
    if exe.is_file():
        return exe
    dest.mkdir(parents=True, exist_ok=True)
    driver = args.cache / "driver.o"
    if not driver.is_file():
        clocks.run([args.cc, *FLAGS, "-c", HERE / "inputs/driver.c", "-o", driver])
    if arm == "rust":
        version = subprocess.check_output([args.rustc, "--version"], text=True)
        if not version.startswith("rustc 1.88.0 "):
            raise ValueError("the original consuming iterator control uses Rust 1.88.0")
        stock = (HERE / "inputs/stock.rs").read_text().replace("HASHER_PATH", "word_hash.rs")
        clocks.put(dest, "stock.rs", stock)
        clocks.put(dest, "word_hash.rs", (source / "core/bench/owned-collections/word_hash.rs").read_text())
        obj = dest / "rust.a"
        family, projection = kind.split("-")
        flags = (["--cfg", "hash_table"] if family == "hash" else []) + (["--cfg", "keys"] if projection == "keys" else [])
        clocks.run([args.rustc, "--crate-type=staticlib", "--edition=2021", "-O", "-C", "target-cpu=x86-64-v3",
                    "-A", "unused_imports", "-A", "dead_code", *flags, dest / "stock.rs", "-o", obj])
    else:
        compiler = core(args, stage)
        native = compiler / ".lake/build/bin/nativeC"
        unit = subprocess.check_output([native, "export", source / "clients" / (kind + ".vive"),
                                        "projection_history", "vive_walk"], text=True,
                                       env=os.environ | {"VIVE_STDLIB": str(source / "core/std")})
        clocks.put(dest, "unit.c", unit)
        entry = re.search(r"static inline (?:int|bool) vv_p_0\([^;]+?\) \{(.+?)\n\}", unit, re.S)[1]
        table = re.search(r"(vv_type_\d+) s\d+;", entry)[1]
        build, consume = re.findall(r"(vv_p_\d+)\(", entry)
        adapter = (HERE / "inputs/adapter.c").read_text()
        for name, value in (("UNIT_C", "unit.c"), ("TABLE_TYPE", table), ("BUILD", build), ("CONSUME", consume)):
            adapter = adapter.replace(name, value)
        clocks.put(dest, "adapter.c", adapter)
        obj = dest / "vive.o"
        runtime = source / "core/runtime" if args.compiler == "historical" else compiler / "runtime"
        clocks.run([args.cc, *FLAGS, "-I", runtime, "-c", dest / "adapter.c", "-o", obj])
    clocks.run([args.cc, driver, obj, "-ldl", "-lpthread", "-lm", "-o", exe])
    return exe


def options(parser):
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_CONSUMING_MAP_CACHE", "/tmp/vive-consuming-map")))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--compiler", choices=("historical", "before", "after"), default="historical")
    parser.add_argument("--issuer-root", type=Path, default=os.environ.get("VIVE_HASH_HISTORY_ISSUERS"))
    parser.add_argument("--core", type=Path, help="matching already built frozen compiler and runtime")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=data("graphs")["stages"], action="append")
    p.add_argument("--sources-only", action="store_true")
    options(p)
    a = p.parse_args()
    for stage in a.stage or data("graphs")["stages"]:
        print(source_tree(a, stage))
        if not a.sources_only:
            for kind in STOCK:
                for role in ("vive", "rust"):
                    print(program(a, stage, kind, role))
