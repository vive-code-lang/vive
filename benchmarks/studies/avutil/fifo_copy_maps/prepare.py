#!/usr/bin/env python3
"""Build the original registered AVFifo controls and the two checked port revisions."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FOOTPRINTS = ROOT / "benchmarks/studies/core/footprints"
sys.path[:0] = [str(FOOTPRINTS), str(HERE.parent), str(ROOT)]
import fifo as issued
from objects import issuer_source
import command_products
import registered
from benchmarks.toolchain_sources import issuer_lock

COHORTS = {"initial": "d969-map", "corrected": "b2d4-map"}
PORTS = {"initial": "d969caada8c358588a2f3b7412242ab78180037a",
         "corrected": "b2d49672e94e50b778f1a06b6311d41170b6e8c0"}
ARMS = ("stock", "scalar", "map")
EXPORTS = ["fifo_init", "fifo_growth", "fifo_capacity", "fifo_relocate", "fifo_write_data",
           "fifo_peek_data", "fifo_drain", "fifo_callback"]
ORIGINAL = HERE / "inputs/ports/ffmpeg/avutil/fifo/benchmark"


def directory(cache):
    return cache.resolve() / "historical" / "avfifo-copy-map"


def original_table(repo, base):
    path = base / "original-fifo-cells.tsv"
    with issuer_lock(path):
        if not path.is_file():
            body = subprocess.check_output(["git", "-C", repo, "show",
                                            "b3194417e04f305fa5c2f6301f19752bde16c521:core/bench/optimizer/copy-runs/fifo-cells.tsv"])
            path.write_bytes(body)
    return path


def adapters(folder, cohort):
    folder.mkdir(parents=True)
    for name in ("fifo_vive.h", "vive_fifo.h", "api.c"):
        shutil.copy2(HERE / "inputs" / name, folder / name)
    if cohort == "corrected":
        subprocess.run(["git", "apply", "--no-index", HERE / "inputs/corrected-adapter.patch"], cwd=folder, check=True)


def checked_library(stock, upstream, work, adapter, objects):
    generated = work / "libvive_fifo.a"
    subprocess.run(["ar", "rcs", generated, *objects], check=True)
    for name in ("fifo_vive.h", "vive_fifo.h"):
        shutil.copy2(adapter / name, work / name)
    overlay = work / "src"
    source = overlay / "libavutil/fifo.c"
    source.parent.mkdir(parents=True)
    donor = upstream / "libavutil/fifo.c"
    shutil.copy2(donor, source)
    subprocess.run(["git", "apply", "--include=libavutil/fifo.c", HERE.parent / "subjects/fifo/ffmpeg.patch"],
                   cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work)}, check=True)
    (work / "config.h").write_text((stock / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_FIFO 1\n")
    lines = subprocess.check_output(["make", "-snW", donor, "V=1", "libavutil/fifo.o"], cwd=stock, text=True)
    command, = [shlex.split(line) for line in lines.splitlines() if " -o libavutil/fifo.o " in line]
    obj = work / "fifo.o"
    for i, argument in enumerate(command):
        if argument.endswith("/fifo.c"):
            command[i] = source
        elif argument.endswith("/fifo.d"):
            command[i] = work / "fifo.d"
    command[command.index("-o") + 1] = obj
    command[1:1] = ["-I", work, "-I", upstream / "libavutil"]
    subprocess.run(command, cwd=stock, check=True)
    lib = work / "libavutil.a"
    shutil.copy2(stock / "libavutil/libavutil.a", lib)
    subprocess.run(["ar", "rcs", lib, obj], check=True)
    return [lib, generated]


def link_client(cc, source, name, stock, upstream, libs):
    subprocess.run([cc, "-std=c11", "-O2", "-D_DEFAULT_SOURCE", "-I", stock, "-I", upstream,
                    source, *libs, "-lm", "-pthread", "-latomic", "-lz", "-o", name], check=True)


def public_model(cc, work, adapter, stock, upstream, libs):
    checks = {}
    for name, source in (("model", adapter / "api.c"), ("upstream", upstream / "libavutil/tests/fifo.c")):
        exe = work / name
        link_client(cc, source, exe, stock, upstream, libs)
        checks[name] = subprocess.check_output([exe], text=True)
    return checks


def build(args, base, cores):
    upstream = registered.source(args)
    stock = command_products.stock(args, upstream)
    if not (stock / "ffmpeg").is_file():
        subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg"], cwd=stock, check=True)
    ffmpeg = stock / "ffmpeg"
    version = subprocess.check_output([ffmpeg, "-version"], text=True).splitlines()[0]
    if not version.startswith("ffmpeg version 8.1.1 "):
        raise ValueError(f"Expected FFmpeg 8.1.1, found {version}")
    target = base / "products"
    with issuer_lock(target):
        if target.is_dir():
            return
        with tempfile.TemporaryDirectory(dir=base) as temporary:
            tree = Path(temporary) / "products"
            common = tree / "stock"
            common.mkdir(parents=True)
            shutil.copy2(ffmpeg, common / "ffmpeg")
            stock_libs = [stock / "libavutil/libavutil.a"]
            link_client(args.gcc, ORIGINAL / "calls.c", common / "calls", stock, upstream, stock_libs)
            checks, qualified = {}, {}
            for cohort, label in COHORTS.items():
                folder = tree / cohort
                adapter = folder / "adapter"
                adapters(adapter, cohort)
                stock_check = folder / "stock"
                stock_check.mkdir()
                reference = public_model(args.gcc, stock_check, adapter, stock, upstream, stock_libs)
                checks[cohort] = json.loads(reference["model"])
                names = EXPORTS.copy()
                if cohort == "corrected":
                    names.insert(6, "fifo_internal_data")
                qualified[cohort] = {}
                for arm, (role, core) in cores.items():
                    work = folder / arm
                    result = issued.group(core, core / ".lake/build/bin/nativeC", role, label, names, args.gcc, work)
                    qualified[cohort][arm] = result
                    libs = checked_library(stock, upstream, work, adapter, [work / (n + ".o") for n in names])
                    link_client(args.gcc, ORIGINAL / "calls.c", work / "calls", stock, upstream, libs)
                    if public_model(args.gcc, work, adapter, stock, upstream, libs) != reference:
                        raise ValueError(f"Public FIFO histories or upstream test output changed in {cohort}/{arm}")
                    if cohort == "corrected":
                        link = command_products.link_template(stock)
                        link[link.index("-o") + 1] = str(work / "ffmpeg")
                        link[link.index("-lavutil")] = str(libs[0])
                        subprocess.run([*link, libs[1]], cwd=stock, check=True)
                changed = [name for name in names if (folder / "scalar" / (name + ".c")).read_bytes()
                           != (folder / "map" / (name + ".c")).read_bytes()]
                qualified[cohort]["changed_C_exports"] = changed
            receipt = dict(ffmpeg=version, ports=PORTS, scalar_issuer=issued.REVISIONS["word"],
                           map_issuer=issued.REVISIONS["map"], historical_map="copy-map-01 at 2165fc42a65a08314089f25193babc3aa90a4120",
                           cc=subprocess.check_output([args.gcc, "--version"], text=True).splitlines()[0],
                           public_model=checks, exports=qualified)
            (tree / "products.json").write_text(json.dumps(receipt, indent=2) + "\n")
            tree.rename(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--stock-build", type=Path, help="existing complete FFmpeg 8.1.1 stock SDK")
    parser.add_argument("--source", type=Path, help="pinned upstream source tree")
    parser.add_argument("--scalar-core", type=Path)
    parser.add_argument("--map-core", type=Path)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    base = directory(args.cache)
    base.mkdir(parents=True, exist_ok=True)
    original_table(args.repo, base)
    cores = {}
    for arm, role, override in (("scalar", "word", args.scalar_core), ("map", "map", args.map_core)):
        core = override or issuer_source(role, issued.REVISIONS[role], base / "issuers", args.repo)
        if not args.stage_only:
            with issuer_lock(core.parent):
                if not (core / ".lake/build/bin/nativeC").is_file():
                    subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
        cores[arm] = (role, core)
    if not args.stage_only:
        build(args, base, cores)
    print(base)


if __name__ == "__main__":
    main()
