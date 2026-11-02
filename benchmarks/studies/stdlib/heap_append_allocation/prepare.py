"""Prepare the original heap-append caller and its four checked placement policies."""
import argparse
from functools import cache
import gzip
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.utf8_marked.prepare import archive, issuer

ORIGINAL = "d940b2baaee96f2fec1d2fd1e51d60c28bf7307f"
REVISIONS = {"historical": ORIGINAL,
             "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
             "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
KINDS = ("append_words", "append_owners")
POLICIES = {"vive": "original", "geo": "geometric", "adopt": "adopt", "both": "combined"}
FILES = ["core/bench/heap-append/" + name + ".vive" for name in (*KINDS, "append", "workload")] + [
    "core/bench/owned-vector/driver.c", "core/std/binary_heap.vive", "core/std/owned_vector.vive",
    "core/runtime/allocation.h", "core/runtime/values.h"]
FLAGS = ["-O3", "-march=x86-64-v3", "-std=c11"]


@cache
def original_units():
    with gzip.open(HERE / "inputs/issued-c.json.gz", "rt") as stream:
        return json.load(stream)


def source_tree(args):
    epoch = "unified" if args.compiler == "after" else "original"
    tree = args.cache / "sources" / epoch
    if not tree.exists():
        tree.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=tree.parent) as temporary:
            stage = Path(temporary) / "source"
            archive(args.repo, ORIGINAL, FILES, stage)
            if epoch == "unified":
                vector = stage / "core/std/owned_vector.vive"
                vector.write_text(vector.read_text().replace("import storage\n", ""))
            # The native queue study owns the three original placement edits.
            (stage / "benchmarks").symlink_to(ROOT / "benchmarks", target_is_directory=True)
            stage.rename(tree)
    return tree


def checked_client(tree, kind, arm):
    if arm == "vive":
        return tree / "core/bench/heap-append" / (kind + ".vive")
    directory = tree / "clients" / arm / kind
    source = directory / "entry.vive"
    if not source.exists():
        directory.mkdir(parents=True, exist_ok=True)
        shared = tree / "benchmarks/cases/stdlib/queues/std_queue_common/sources.py"
        runpy.run_path(str(shared))["heap_placement"](tree, directory, POLICIES[arm], kind.removeprefix("append_"))
    return source


def checked_object(args, tree, kind, arm, product):
    obj = product / (arm + ".o")
    if obj.exists():
        return obj
    key = kind + "-" + arm
    if args.compiler == "retained":
        code = original_units()[key]
        runtime = tree / "core/runtime"
    else:
        core = args.core or issuer(args, REVISIONS[args.compiler])
        code = subprocess.check_output([core / ".lake/build/bin/nativeC", "export", checked_client(tree, kind, arm),
                                        kind + "_run", "vive_" + kind], text=True)
        if args.compiler == "historical" and code != original_units()[key]:
            raise ValueError(f"{key} differs from the original issued C")
        runtime = core / "runtime"
    unit = product / (arm + ".c")
    unit.write_text(code)
    subprocess.run([args.cc, *FLAGS, "-DVIVE_OBSERVE=0", "-I", runtime, "-c", unit, "-o", obj], check=True)
    return obj


def program(args, kind, arm, audit):
    product = args.cache / "actors" / args.compiler / kind
    name = arm + ("-audit" if audit else "")
    exe = product / name
    if exe.is_file():
        return exe
    product.mkdir(parents=True, exist_ok=True)
    tree = source_tree(args)
    obj = checked_object(args, tree, kind, arm, product)
    clocks = args.cache / "clocks"
    clocks.mkdir(exist_ok=True)
    clock = clocks / (kind + ("-audit.o" if audit else ".o"))
    if not clock.is_file():
        defines = ["-DKERNEL=vive_" + kind] + (["-DOWNED_ALLOC_AUDIT=1"] if audit else [])
        subprocess.run([args.cc, *FLAGS, *defines, "-c", tree / "core/bench/owned-vector/driver.c", "-o", clock],
                       check=True)
    objects = [clock]
    if audit:
        trace = clocks / "trace.o"
        if not trace.is_file():
            subprocess.run([args.cc, *FLAGS, "-c", HERE / "inputs/trace.c", "-o", trace], check=True)
        objects.append(trace)
    subprocess.run([args.cc, *objects, obj, "-pthread", "-lm", "-ldl", "-o", exe], check=True)
    return exe


def options(parser):
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_HEAP_APPEND_CACHE", "/tmp/vive-heap-append")))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--compiler", choices=("retained", *REVISIONS), default="retained",
                        help="relink the original issued C, or issue the original source with the selected Core")
    parser.add_argument("--core", type=Path, help="already built nativeC and runtime for the selected compiler")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    tree = source_tree(args)
    for kind in KINDS:
        for arm in POLICIES:
            print(checked_client(tree, kind, arm))
            if not args.sources_only:
                for audit in (False, True):
                    print(program(args, kind, arm, audit))
