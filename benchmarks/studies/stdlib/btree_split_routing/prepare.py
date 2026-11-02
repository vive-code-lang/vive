"""Build the actual consuming and ordered lifecycle programs in both link orders."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.utf8_marked.prepare import issuer

PRIOR = "09d940c524ca6aa1603dd1fad70493d92c1f9097"
MEDIAN = "e1add92d46f46d0dcf4758df475efc2a81197170"
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
CACHE = Path(os.environ.get("VIVE_BTREE_ROUTING_CACHE", "/tmp/vive-btree-split-routing"))
ROLES = {"historical": ("median", "prior"), "shipping": ("after", "before", "cpp", "rust"),
         "shipping-routing": ("after", "restart")}
SOURCES = {"prior": PRIOR, "median": MEDIAN, "before": BEFORE, "after": AFTER,
           "restart": AFTER, "cpp": AFTER, "rust": AFTER}
ISSUERS = {"prior": PRIOR, "median": PRIOR, "before": BEFORE, "after": AFTER, "restart": AFTER}
MODES = {"map_into": (0, 3, 5), "set_into": (0, 3, 5), "ordered_map": (0, 1), "ordered_set": (0, 1)}
LAYOUTS = ("clock-first", "kernel-first")
PATHS = ("core/std", "core/bench/btree-into", "core/bench/btree-bounds", "core/bench/borrowed_lookup",
         "core/bench/ordered", "core/bench/algorithms/measure.py", "core/bench/lifecycles.py",
         "core/bench/owned-vector/driver.c", "core/bench/byte_trace_driver.c")
FLAGS = ["-O3", "-march=x86-64-v3"]


def command(*args, **kwargs):
    subprocess.run([str(arg) for arg in args], check=True, **kwargs)


def stage(args, revision):
    target = args.cache / "inputs" / revision
    if not target.is_dir():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "source"
            tree.mkdir()
            with tempfile.TemporaryFile() as archive:
                command("git", "-C", args.repo, "archive", revision, "--", *PATHS, stdout=archive)
                archive.seek(0)
                command("tar", "-xf", "-", "-C", tree, stdin=archive)
            tree.rename(target)
    return target / "core"


def restart_source(args):
    target = args.cache / "inputs" / "shipping-restart"
    if not target.is_dir():
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "core"
            shutil.copytree(stage(args, AFTER), tree)
            def split_arm(root):
                leaf = (root / "std/btree.vive").read_text().split("private proc tree_leaf<", 1)[1]
                return leaf.split("\nsplit:\n", 1)[1].split("\nnext:\n", 1)[0]
            path = tree / "std/btree.vive"
            current = path.read_text()
            # Select only the checked arm following tree_split. The shipping
            # signature, key comparison, insertion, ownership and all other
            # operations continue to come from the shipping standard library.
            selected = split_arm(stage(args, MEDIAN))
            if split_arm(tree) != selected:
                raise ValueError("the shipping child-split arm differs from the published median route")
            current = current.replace("\nsplit:\n" + selected + "\nnext:\n",
                                      "\nsplit:\n" + split_arm(stage(args, PRIOR)) + "\nnext:\n", 1)
            path.write_text(current)
            tree.rename(target)
    return target


def product(args, role, kind, layout):
    return args.cache / "actors" / role / (kind + "-" + layout)


def build(args, role, kind):
    if all(product(args, role, kind, layout).is_file() for layout in LAYOUTS):
        return
    source = restart_source(args) if role == "restart" else stage(args, SOURCES[role])
    actors = args.cache / "actors" / role
    actors.mkdir(parents=True, exist_ok=True)
    family = source / "bench" / ("btree-into" if kind.endswith("_into") else "ordered")
    symbol = ("run_" if role in ("cpp", "rust") else "vive_") + kind
    clock = actors / (kind + "-clock.o")
    command(args.cc, *FLAGS, "-std=c11", "-DKERNEL=" + symbol, "-c",
            source / "bench/owned-vector/driver.c", "-o", clock)
    linker = args.cc
    if role == "cpp":
        obj = actors / (family.name + ".o")
        linker = args.cxx
        if not obj.is_file():
            command(linker, *FLAGS, "-std=c++20", "-c", family / "controls.cpp", "-o", obj)
    elif role == "rust":
        obj = actors / (family.name + ".a")
        if not obj.is_file():
            command(args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
                    "-Ctarget-cpu=x86-64-v3", family / "controls.rs", "-o", obj)
    else:
        pin = ISSUERS[role]
        core = issuer(args, pin)
        obj, unit = actors / (kind + ".o"), actors / (kind + ".c")
        with unit.open("w") as out:
            command(core / ".lake/build/bin/nativeC", "export", family / (kind + ".vive"), kind + "_run",
                    symbol, stdout=out)
        command(args.cc, *FLAGS, "-std=c11", "-I", core / "runtime", "-DVIVE_OBSERVE=0", "-c", unit, "-o", obj)
    for layout, objects in zip(LAYOUTS, ((clock, obj), (obj, clock))):
        # Resolve the same Rust archive members whichever object comes first.
        required = ["-Wl,-u," + symbol] if role == "rust" else []
        command(linker, *required, *objects, "-pthread", "-lm", "-ldl", "-o", product(args, role, kind, layout))


def options(parser):
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--comparison", choices=ROLES, default="historical")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "gcc-13"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--kind", choices=MODES, action="append")
    args = parser.parse_args()
    for role in ROLES[args.comparison]:
        stage(args, SOURCES[role])
        if role == "restart":
            restart_source(args)
        if not args.sources_only:
            for kind in args.kind or MODES:
                build(args, role, kind)
