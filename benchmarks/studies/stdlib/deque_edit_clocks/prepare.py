"""Build the original deque clients and the matched shipping compiler controls."""
import argparse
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
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

INPUTS = HERE / "inputs"
PROFILES = json.loads((INPUTS / "profiles.json").read_text())
SHIPPING = {"before": "b5df8260c", "after": "c6014b6e7"}
COMMON = ROOT / "benchmarks/cases/stdlib/queues/std_queue_common"
HISTORICAL = {
    "swap": {"source": ("swap-source", "early"), "occupied": ("swap-occupied", "occupied"), "rust": ("swap-source", "rust")},
    "range": {"vive": ("range", "early"), "rust": ("range", "rust")},
    "remove": {"vive": ("remove", "early"), "rust": ("remove", "rust")},
    "slide": {"scalar": ("slide-scalar", "scalar"), "bulk": ("slide-bulk", "bulk"), "rust": ("slide-scalar", "rust")},
    "helper": {"library": ("slide-library", "provider"), "bulk": ("slide-bulk", "bulk"), "rust": ("slide-scalar", "rust")},
}
PUBLIC_SOURCE = {"swap": "swap-source", "range": "range", "remove": "remove", "slide": "slide-scalar", "helper": "slide-library"}
KINDS = {"swap": "swap", "range": "range", "remove": "shift", "slide": "shift", "helper": "shift"}
CFLAGS = ["-O3", "-std=c11", "-march=x86-64-v3"]
RFLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
LAYOUTS = ("clock-first", "kernel-first")


def call(argv, **options):
    return subprocess.check_output([str(v) for v in argv], text=True, **options)


def restore(args, label, unified=False):
    recipe = PROFILES["sources"][label]
    dest = args.cache / "sources" / (label + ("-unified" if unified else ""))
    with issuer_lock(dest):
        if not dest.is_dir():
            with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
                stage = Path(tmp) / "tree"
                stage.mkdir()
                files = call(["git", "-C", args.repo, "ls-tree", "-r", "--name-only", recipe["base"], "--", *recipe["paths"]]).splitlines()
                archive(args.repo, recipe["base"], files, stage)
                if "patch" in recipe:
                    apply_patch(stage, INPUTS / recipe["patch"])
                if unified:
                    for path in stage.rglob("*.vive"):
                        path.write_text(path.read_text().replace("import storage\n", ""))
                stage.rename(dest)
    return dest


def compiler(args, label):
    overrides = dict(value.split("=", 1) for value in args.issuer)
    if label in overrides:
        return Path(overrides[label]).resolve()
    if label in SHIPPING:
        pin = SHIPPING[label]
        recipe = {"base": pin, "original": pin}
    else:
        recipe = PROFILES["issuers"][label]
    return prepare_core(args.repo, args.issuers or args.cache, recipe["original"], base=recipe["base"],
                        patch=INPUTS / recipe["patch"] if "patch" in recipe else None)


def roles(scope, comparison):
    if comparison == "historical":
        return HISTORICAL[scope]
    source = PUBLIC_SOURCE[scope]
    return {name: (source, name) for name in ("before", "after", "cpp", "rust")}


def resolve_binding(args, core, source, entry, procedure, label, tree):
    if label in SHIPPING:
        resolver = args.cache / "resolvers" / (label + ".lean")
        if not resolver.is_file():
            resolver.parent.mkdir(parents=True, exist_ok=True)
            resolver.write_text(call(["git", "-C", args.repo, "show", SHIPPING[label] + ":core/bench/slice-match/query-only/Worker.lean"]))
    else:
        resolver = tree / "core/bench/slice-match/query-only/Worker.lean"
    symbol = call([args.lake, "env", "lean", "--run", resolver, source, entry, procedure], cwd=core).strip()
    return symbol


def build_kind(args, tree, source, kind, label, core, out):
    resident = kind.startswith("range_")
    owner = kind.endswith("_owner")
    bench = source.parent
    driver = tree / "core/bench/owned-vector/driver.c"
    clock = out / (kind + "-clock.o")
    obj = out / (kind + (".a" if label == "rust" else ".o"))
    link = args.cc
    bridge = []
    if resident:
        call([args.cc, *CFLAGS, "-DPREPARE=prepare_query", "-DKERNEL=run_query", "-c", driver, "-o", clock])
        shared = out / "bridge.o"
        if not shared.is_file():
            call([args.cc, *CFLAGS, "-c", tree / "core/bench/slice-match/query-only/bridge.c", "-o", shared])
        bridge = [shared]
    else:
        prefix = "run_" if label in ("cpp", "rust") else "vive_"
        call([args.cc, *CFLAGS, "-DKERNEL=" + prefix + kind, "-c", driver, "-o", clock])
    if label == "rust":
        flags = ["--cfg", "owner"] if resident and owner else []
        call([args.rustc, *RFLAGS, *flags, bench / ("stock.rs" if resident else "clock.rs"), "-o", obj])
    elif label == "cpp":
        link = args.cxx
        cpp = HERE / "range_fixture.cpp" if resident else COMMON / ("swap.cpp" if kind.startswith("swap_") else "shift.cpp")
        call([link, "-O3", "-std=c++20", "-march=x86-64-v3", "-I", COMMON, "-DOWNER=" + str(int(owner)), "-c", cpp, "-o", obj])
    else:
        sub = out / kind
        sub.mkdir()
        unit = sub / "unit.c"
        body = call([core / ".lake/build/bin/nativeC", "export", source, kind, "vive_" + kind])
        unit.write_text(body)
        flags = ["-I", core / "runtime", "-DVIVE_OBSERVE=0"]
        if resident:
            worker = {name: resolve_binding(args, core, source, kind, procedure, label, tree) for name, procedure in
                      (("MAKE", "make_" + kind.split("_")[1]), ("RELEASE", "release"), ("TRAVERSE", "traverse"))}
            for name, symbol in worker.items():
                if symbol not in body and symbol.startswith("vv_p_"):
                    worker[name] = re.search(r'\b(vv_local_\w+_p_' + symbol[5:] + r')\(', body).group(1)
            ring = re.search(r'\b' + worker["MAKE"] + r'\((vv_(?:local_\w+_)?type_\d+)\s*\*', body).group(1)
            defines = {name: "#define " + name + " " + symbol for name, symbol in worker.items()}
            if label in SHIPPING:
                defines["MAKE"] = "#define MAKE(r,n,m) " + worker["MAKE"] + "((r), *(n), *(m))"
                defines["TRAVERSE"] = "#define TRAVERSE(r,m,o) " + worker["TRAVERSE"] + "((r), *(m), (o))"
            (sub / "ring.h").write_text("#define RING " + ring + "\n" + "\n".join(defines.values()) + "\n")
            (sub / "bindings.json").write_text(json.dumps({"ring": ring, **worker}, indent=2) + "\n")
            flags += ["-I", sub, "-DOWNER=" + str(int(owner))]
            unit = bench / "fixture.c"
        call([args.cc, *CFLAGS, *flags, "-c", unit, "-o", obj])
    for layout in LAYOUTS:
        objects = [clock, *bridge, obj] if layout == "clock-first" else [obj, *bridge, clock]
        root = "state_query" if resident else ("run_" if label in ("cpp", "rust") else "vive_") + kind
        preserve = ["-Wl,-u," + root]
        call([link, *preserve, *objects, "-pthread", "-lm", "-ldl", "-o", out / (kind + "-" + layout)])


def product(args, source_label, label, scope):
    tree = restore(args, source_label, label == "after")
    recipe = PROFILES["sources"][source_label]
    source = tree / recipe["entry"]
    core = None if label in ("rust", "cpp") else compiler(args, label)
    if args.sources_only:
        return tree, core
    dest = args.cache / "actors" / source_label / label
    with issuer_lock(dest):
        if not dest.is_dir():
            if core:
                native = core / ".lake/build/bin/nativeC"
                if not native.is_file():
                    with issuer_lock(native):
                        if not native.is_file():
                            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
            with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
                stage = Path(tmp) / "products"
                stage.mkdir()
                for suffix in ("word", "owner"):
                    build_kind(args, tree, source, KINDS[scope] + "_" + suffix, label, core, stage)
                (stage / "source.json").write_text(json.dumps({"source": recipe["original"], "issuer": str(core) if core else label,
                                                               "cc": args.cc, "cxx": args.cxx, "rustc": args.rustc}, indent=2) + "\n")
                stage.rename(dest)
    return tree, dest


def arguments(parser):
    parser.add_argument("scope", choices=HISTORICAL)
    parser.add_argument("--comparison", choices=("historical", "shipping"), default="historical")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "vive-bench/deque-edit-clocks")
    parser.add_argument("--issuers", type=Path)
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--sources-only", action="store_true")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    args = parser.parse_args()
    for role, (source, issuer) in roles(args.scope, args.comparison).items():
        print(role, *product(args, source, issuer, args.scope))
