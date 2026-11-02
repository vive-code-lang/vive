#!/usr/bin/env python3
"""Measure the original 64-call trailing-byte scan and its compiler controls."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CASE = ROOT / "benchmarks/cases/stdlib/primitives/std_byte_trim_end"
ISSUER = "2217b9d81536a77ef9eeb0d6cf80b137c3ae2565"
PROVED = "517a05250f1f3779d46522d27686214200ab21b5"
SOURCE = "538c517ba63175b1efbdbd85d5c90dcd6f268d3d"
CORE_FILES = ("Vive", "Vive.lean", "NativeMain.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "runtime", "std")
METHODS = ("checked", "cpp-reverse", "cpp-words", "rust-reverse", "rust-words")
PACKETS = ("interframe", "imx30-pal")


def command(*args, **opts):
    return subprocess.run(list(map(str, args)), check=True, **opts)


def checkout(repo, revision, paths, dest):
    marker = dest / "source-revision"
    if marker.is_file() and marker.read_text().strip() == revision:
        return
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryFile() as archive:
        command("git", "-C", repo, "archive", revision, *paths, stdout=archive)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as files:
            files.extractall(dest, filter="data")
    marker.write_text(revision + "\n")


def issuer(repo, cache, revision, provided, lake):
    if provided:
        return provided.resolve()
    dest = cache / "issuers" / revision
    core = dest / "core"
    if not (core / ".lake/build/bin/nativeC").is_file():
        checkout(repo, revision, ["core/" + name for name in CORE_FILES], dest)
        command(lake, "build", "nativeC", cwd=core)
    return core


def export(core, source, symbol, output):
    with output.open("wb") as dst:
        command(core / ".lake/build/bin/nativeC", "export", source, symbol, "vive_" + symbol, stdout=dst)


def remove_checks(code, mode):
    if mode in ("wide", "both"):
        code, count = re.subn(r"  if \(a0\.len < 8 \|\| offset > a0\.len - 8\) goto L\d+;\n", "", code)
        if count != 1:
            raise ValueError("the original wide-load check was not identified")
    if mode in ("scalar", "both"):
        code, count = re.subn(r"if \(!\((s\d+) < a0\.len\)\) goto L\d+; (s\d+ = a0\.data\[\1\];)", r"\2", code)
        if count != 2:
            raise ValueError("the original scalar checks were not identified")
    return code


def build(args):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    original = issuer(args.repo, cache, ISSUER, args.core, args.lake)
    proved = issuer(args.repo, cache, PROVED, args.proved_core, args.lake)
    source = cache / "sources"
    checkout(args.repo, SOURCE, ["core/std/byte_search.vive"], source)
    shared = source / "core/std/byte_search.vive"
    split = source / "split.vive"
    split.write_text(shared.read_text().replace("  eq lanes value -> trimmed done",
                                                "  eq lanes value -> shorter done\nshorter: set n pos\n  jump tail"))
    cpp, rust = cache / "cpp.o", cache / "rust.a"
    command(args.cxx, "-std=c++20", "-O3", "-c", CASE / "baseline.cpp", "-o", cpp)
    command(args.rustc, "--edition=2021", "-O", "-Cpanic=abort", "--crate-type=staticlib", CASE / "baseline.rs", "-o", rust)
    products = {}

    def link(name, unit, runtime, definitions=()):
        target = cache / name
        target.mkdir(exist_ok=True)
        obj = target / "scan.o"
        command(args.cc, "-O3", "-std=c11", "-fPIC", "-I", runtime, *definitions, "-c", unit, "-o", obj)
        command(args.cc, "-O3", HERE / "driver.c", obj, cpp, rust, "-ldl", "-lm", "-lpthread", "-o", target / "compare")
        command(args.cc, "-O3", HERE / "guard.c", obj, "-o", target / "guard")
        protected = command(target / "guard", capture_output=True, text=True).stdout.strip()
        products[name] = {"guard": protected, "c_bytes": unit.stat().st_size, "object_bytes": obj.stat().st_size}

    original_unit = cache / "original.c"
    export(original, shared, "byte_trim_end", original_unit)
    for mode in ("full", "wide", "scalar", "both"):
        unit = cache / (mode + ".c")
        unit.write_text(remove_checks(original_unit.read_text(), mode))
        link(mode, unit, original / "runtime")
    for name, core, program in (("public-split",original,split),("proved-shared",proved,shared),("proved-split",proved,split)):
        unit = cache / (name + ".c")
        export(core, program, "byte_trim_end", unit)
        link(name, unit, core / "runtime")
    if args.prepared:
        prepared = args.prepared.resolve()
        for arm in ("before", "after"):
            unit = prepared / "kernels/std_byte_trim_end" / (arm + ".c")
            link(arm, unit, prepared / "runtime" / arm, ["-Dvive_bench_std_byte_trim_end=vive_byte_trim_end"])
    (cache / "products.json").write_text(json.dumps(products, indent=2) + "\n")


def count(cache, program, method, packet):
    path = CASE / (packet + ".packet")
    with tempfile.TemporaryDirectory(prefix="vive-byte-suffix-") as scratch:
        trace = Path(scratch) / "callgrind.out"
        p = command("valgrind", "-q", "--tool=callgrind", "--collect-atstart=no",
                    "--callgrind-out-file=" + str(trace), cache / program / "compare",
                    METHODS.index(method), path, capture_output=True, text=True)
        kept = 121191 if packet == "imx30-pal" else 5986
        if p.stdout.strip() != f"{path.stat().st_size} bytes, {kept} kept, 64 calls":
            raise ValueError("original packet prefix differs: " + p.stdout.strip())
        total = next(int(l.split()[1]) for l in trace.read_text().splitlines() if l.startswith("totals:"))
        return {"program":program, "method":method, "packet":packet, "input_bytes":path.stat().st_size,
                "kept_bytes":kept, "calls":64, "guest_instructions":total, "guest_instructions_per_call":total / 64}


def run(args):
    products = json.loads((args.cache / "products.json").read_text())
    packets = args.packet or (PACKETS if args.all else ("imx30-pal",))
    if args.family == "comparators":
        cells = [("full", method) for method in METHODS]
        cells += [(arm, "checked") for arm in ("before","after") if arm in products]
    elif args.family == "bounds":
        cells = [(name,"checked") for name in ("full","wide","scalar","both")]
    else:
        cells = [(name,"checked") for name in ("full","public-split","proved-shared","proved-split")]
    order = cells + list(reversed(cells)) if args.all else cells
    observations = [count(args.cache, name, method, packet) for packet in packets for name,method in order]
    result = {"family":args.family, "original_issuer":ISSUER, "proved_issuer":PROVED,
              "native_products":products, "qualified":True, "rows":observations}
    encoded = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(encoded)
    print(encoded, end="")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("stage","prepare","run"))
    ap.add_argument("family", nargs="?", choices=("comparators","bounds","loop"), default="comparators")
    ap.add_argument("--repo", type=Path, default=ROOT)
    ap.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_BYTE_SUFFIX_CACHE", ROOT / ".research-cache/byte-suffix")))
    ap.add_argument("--core", type=Path, help="prepared 2217b9d8 Core directory")
    ap.add_argument("--proved-core", type=Path, help="prepared 517a05250 Core directory")
    ap.add_argument("--prepared", type=Path, help="four-arm portable benchmark inputs")
    ap.add_argument("--lake", default="lake")
    ap.add_argument("--cc", default="clang-18")
    ap.add_argument("--cxx", default="clang++-18")
    ap.add_argument("--rustc", default="rustc")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--packet", choices=PACKETS, action="append")
    ap.add_argument("--out", type=Path)
    args=ap.parse_args()
    if args.action == "stage":
        for pin in (ISSUER, PROVED):
            checkout(args.repo, pin, ["core/" + name for name in CORE_FILES], args.cache / "issuers" / pin)
        checkout(args.repo, SOURCE, ["core/std/byte_search.vive"], args.cache / "sources")
    elif args.action == "prepare":
        build(args)
    else:
        run(args)


if __name__ == "__main__":
    main()
