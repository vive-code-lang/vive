#!/usr/bin/env python3
"""Build the three public scalar UTF-8 instruction controls at their measured revisions."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

SOURCE = "b60d77bb06b82b337850a6bd7fe581f95ff3c23c"
ISSUER = "c6a2bfdcf33783e1459468f1f8ec0789e952f70a"
TABLE = "784233243753a3ce0452e338438cf7584b028811"
BENCH = Path("core/bench/utf8")
ROLES = ("vive", "rust", "icu")


def directory(cache):
    return cache.resolve() / "historical" / "utf8-scalar-instructions"


def program_source(repo, base):
    target = base / "input"
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=base) as temporary:
                tree = Path(temporary) / "source"
                tree.mkdir()
                files = [str(BENCH / name) for name in ("cost.py", "cost-driver.c", "cost.cpp", "cost.rs")]
                archive(repo, SOURCE, ["LICENSE", "NOTICE", "core/bench/owned-vector/scoped_ir.py", *files], tree)
                restore_program(repo, SOURCE, str(BENCH / "client.vive"), tree)
                archive(repo, TABLE, [str(BENCH / "results/instructions.tsv")], tree)
                tree.rename(target)
    return target


def build(args, source, core, target):
    native = core / ".lake/build/bin/nativeC"
    with issuer_lock(core.parent):
        if not native.is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    tools = {name: subprocess.check_output(command, text=True).splitlines()[0]
             for name, command in (("clang", [args.cc, "--version"]), ("clangpp", [args.cxx, "--version"]),
                                   ("rust", [args.rustc, "--version"]), ("icu", ["pkg-config", "--modversion", "icu-uc"]))}
    if not tools["rust"].startswith("rustc 1.88.0 ") or tools["icu"] != "74.2":
        raise ValueError("The measured controls use rustc 1.88.0 and ICU 74.2 headers.")
    flags = ["-O3", "-march=x86-64-v3"]
    study = source / BENCH
    with issuer_lock(target):
        if target.is_dir():
            return
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "products"
            tree.mkdir()
            main = tree / "main.o"
            subprocess.run([args.cc, *flags, "-std=c11", "-c", study / "cost-driver.c", "-o", main], check=True)
            for operation in ("scan", "owned"):
                unit = tree / (operation + ".c")
                with unit.open("wb") as output:
                    subprocess.run([native, "export", study / "client.vive", operation, "vive_" + operation],
                                   stdout=output, check=True)
                subprocess.run([args.cc, *flags, "-std=c11", "-I", core / "runtime", "-c", unit,
                                "-o", tree / (operation + ".o")], check=True)
            subprocess.run([args.cc, main, tree / "scan.o", tree / "owned.o", "-o", tree / "vive"], check=True)
            subprocess.run([args.cxx, *flags, "-std=c++20", "-stdlib=libstdc++", study / "cost.cpp",
                            main, "-o", tree / "icu"], check=True)
            subprocess.run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-C", "opt-level=3",
                            "-C", "target-cpu=x86-64-v3", "-C", "panic=abort", study / "cost.rs",
                            "-o", tree / "stock.a"], check=True)
            subprocess.run([args.cc, main, tree / "stock.a", "-ldl", "-lm", "-lpthread", "-o", tree / "rust"], check=True)
            receipt = dict(source=SOURCE, issuer=ISSUER, table=TABLE, tools=tools, target="x86-64-v3",
                           programs={name: (tree / name).stat().st_size for name in ROLES})
            (tree / "products.json").write_text(json.dumps(receipt, indent=2) + "\n")
            tree.rename(target)


def build_checkers(args, source, programs, target):
    with issuer_lock(target):
        if target.is_dir():
            return
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "checkers"
            tree.mkdir()
            main = tree / "main.o"
            subprocess.run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-c", HERE / "check_frame.c",
                            "-o", main], check=True)
            subprocess.run([args.cc, main, programs / "scan.o", programs / "owned.o", "-o", tree / "vive"], check=True)
            subprocess.run([args.cxx, "-O3", "-march=x86-64-v3", "-std=c++20", "-stdlib=libstdc++",
                            source / BENCH / "cost.cpp", main, "-o", tree / "icu"], check=True)
            subprocess.run([args.cc, main, programs / "stock.a", "-ldl", "-lm", "-lpthread",
                            "-o", tree / "rust"], check=True)
            tree.rename(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    base = directory(args.cache)
    source = program_source(args.repo, base)
    core = prepare_core(args.repo, args.cache.resolve(), ISSUER)
    if not args.stage_only:
        build(args, source, core, base / "programs")
        build_checkers(args, source, base / "programs", base / "frame-checkers")
    print(base)


if __name__ == "__main__":
    main()
