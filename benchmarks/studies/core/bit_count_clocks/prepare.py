"""Link the original bit-count clocks and actual C++, Rust and checked exports."""
import argparse
from functools import cache
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT))
from observations import ARMS, HOSTS, PADS
from benchmarks.studies.stdlib.utf8_marked.prepare import archive, issuer

PRIOR = "5599f28bef08715559bdd4a7a79cc7f4fb8b7d66"
SELECTED = "80025b367b1f3878ed755db85d532426eeeb6659"
FROZEN = {"parent": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "candidate": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
FLAGS = ["-O3", "-march=x86-64-v3", "-ffunction-sections"]
OPT = "core/bench/optimizer/"
UNARY = OPT + "word-narrow/unary/"
EBML = OPT + "bit-counts/ebml/"
COMMON = ["core/runtime/values.h", "core/runtime/allocation.h", "core/std/bit_reader.vive",
          "ports/ffmpeg/mkv_mux/ebml.vive"]
CONTROLS = [UNARY + n for n in ("clock.c", "wordwise/controls.cpp", "wordwise/controls.rs")] + [
    EBML + n for n in ("clock.c", "controls.cpp", "controls.rs", "check.py")]


@cache
def units():
    with gzip.open(HERE / "inputs/issued-c.json.gz", "rt") as stream:
        return json.load(stream)


def source_tree(args, revision):
    tree = args.cache / "inputs" / revision
    if not tree.is_dir():
        tree.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=tree.parent) as temporary:
            stage = Path(temporary) / "source"
            archive(args.repo, revision, COMMON + (CONTROLS if revision == SELECTED else []), stage)
            stage.rename(tree)
    return tree


def symbol(suite):
    return "bits_unary_bounded" if suite == "unary" else "ebml_float_bits"


def issued(args, suite, arm):
    if args.compiler == "historical":
        key = (("ebml" if suite == "prototype" else suite) + "-parent"
               if arm == "parent" else suite + "-candidate")
        runtime = source_tree(args, PRIOR if arm == "parent" else SELECTED) / "core/runtime"
        return units()[key], runtime
    core = (args.before_core if arm == "parent" else args.after_core) or issuer(args, FROZEN[arm])
    source = core / "std/bit_reader.vive" if suite == "unary" else source_tree(args, PRIOR) / COMMON[-1]
    if suite != "unary" and arm == "candidate":
        # Unified Core supplies these storage operations without the old import.
        unified = args.cache / "inputs/unified-ebml.vive"
        unified.write_text(source.read_text().removeprefix("import storage\n"))
        source = unified
    code = subprocess.check_output([core / ".lake/build/bin/nativeC", "export", source, symbol(suite),
                                    "vive_entry"], text=True)
    return code, core / "runtime"


def build(args, suite, host):
    name = symbol(suite)
    kind = "unary" if suite == "unary" else "ebml"
    variant = "ebml" if suite == "prototype" and args.compiler == "shipping" else suite
    product = args.cache / "actors" / args.compiler / variant / host
    if (product / "layout.json").is_file():
        return product
    product.mkdir(parents=True, exist_ok=True)
    source = source_tree(args, SELECTED)
    harness = source / (UNARY if kind == "unary" else EBML)
    controls = harness / "wordwise" if kind == "unary" else harness
    cc, cxx = (args.clang, args.clangxx) if host == "clang-18" else (args.gcc, args.gxx)
    define = "-DTARGET=" + ("4" if kind == "unary" else "5")
    clock = product / (name + "-clock.o")
    clock_source = harness / "clock.c"
    macros = []
    if args.compiler == "historical" and kind == "unary":
        # Its assertions embed __FILE__. Restore the measured caller's literal
        # so the linked clock and its executable sections reproduce exactly.
        original_path = "/tmp/vive-opt-01a175c3/word-narrow/core/bench/optimizer/word-narrow/unary/clock.c"
        macros = [f"-fmacro-prefix-map={clock_source}={original_path}"]
    subprocess.run([cc, "-std=c11", *FLAGS, define, *macros, "-c", clock_source, "-o", clock], check=True)
    version = subprocess.check_output([args.rustc, "--version"], text=True)
    if not version.startswith("rustc 1.95.0 "):
        raise ValueError("the original native-cast and unary controls use Rust 1.95.0")
    layout = []
    for arm in ARMS:
        obj = product / (arm + "-" + name + ".o")
        if arm in ("parent", "candidate"):
            text, runtime = issued(args, suite, arm)
            unit = obj.with_suffix(".c")
            unit.write_text(text)
            command = [cc, "-std=c11", *FLAGS, "-I", runtime, "-c", unit, "-o", obj]
        elif arm == "cpp":
            command = [cxx, "-std=c++20", *FLAGS, define, "-c", controls / "controls.cpp", "-o", obj]
        else:
            command = [args.rustc, "--edition=2021", "--crate-type=lib", "--cfg", kind, "--emit=obj",
                       "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3", "-C", "panic=abort",
                       controls / "controls.rs", "-o", obj]
        subprocess.run(command, check=True)
        for pad in PADS:
            script = product / f"place-{pad}.ld"
            script.write_text("SECTIONS { .vive_entry ALIGN(64) : { . += " + str(pad)
                              + "; KEEP(*(.text.vive_entry)) } } INSERT BEFORE .text;\n")
            executable = product / f"{arm}-{name}-{pad}"
            subprocess.run([cc, clock, obj, "-Wl,-T," + str(script), "-o", executable], check=True)
            entry = next(line.split() for line in subprocess.check_output(["nm", "-S", executable], text=True).splitlines()
                         if line.endswith(" vive_entry"))
            address, size = int(entry[0], 16), int(entry[1], 16)
            if address % 64 != pad:
                raise ValueError((executable, address, pad))
            layout.append(dict(arm=arm, pad=pad, entry_address=address, entry_bytes=size))
    if kind == "ebml":
        subprocess.run([sys.executable, harness / "check.py", "--objects", product, "--cc", cc], check=True)
    (product / "layout.json").write_text(json.dumps(layout, indent=2) + "\n")
    return product


def options(parser):
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_BIT_COUNT_CLOCK_CACHE", "/tmp/vive-bit-count-clocks")))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--compiler", choices=("historical", "shipping"), default="historical")
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--clang", default="clang-18")
    parser.add_argument("--clangxx", default="clang++-18")
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--gxx", default="g++-13")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--suite", choices=("prototype", "ebml", "unary"), action="append")
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    print(source_tree(args, PRIOR), source_tree(args, SELECTED))
    if not args.sources_only:
        for suite in args.suite or ("prototype", "ebml", "unary"):
            for host in HOSTS:
                print(build(args, suite, host))
