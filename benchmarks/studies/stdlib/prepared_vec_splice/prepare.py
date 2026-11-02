"""Build the original prepared Vec splice clients and the matched native controls."""
import argparse
from functools import cache
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.utf8_marked.prepare import archive, issuer

BENCH = Path("core/bench/vector-splice")
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
CPP_SOURCE = ROOT / "benchmarks/cases/stdlib/vectors/std_vector_common/predicates.cpp"
FLAGS = ["-O3", "-march=x86-64-v3", "-std=c11"]


@cache
def data(name):
    with gzip.open(HERE / "inputs" / (name + ".json.gz"), "rt") as f:
        return json.load(f)


def source_tree(args, revision):
    tree = args.cache / "sources" / revision
    if not tree.is_dir():
        tree.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=tree.parent) as temporary:
            prepared = Path(temporary) / "source"
            archive(args.repo, revision, [str(BENCH), "core/std"], prepared)
            prepared.rename(tree)
    return tree


def roles(stage):
    return tuple(FROZEN) if stage == "controls" else (stage,)


def pins(role):
    if role in FROZEN:
        return FROZEN[role], FROZEN[role]
    row = data("history")[role]
    return row["source"], row["issuer"]


def actor(args, role):
    source_revision, issuer_revision = pins(role)
    tree = source_tree(args, source_revision)
    dest = args.cache / "actors" / role
    exe = dest / "client"
    if (dest / "build.json").is_file():
        return exe
    started = time.monotonic_ns()
    supplied = getattr(args, role + "_core", None) if role in FROZEN else args.core
    core = supplied.resolve() if supplied else issuer(args, issuer_revision)
    dest.mkdir(parents=True, exist_ok=True)
    src = tree / BENCH
    proc = src / "measure.vive"
    unit = dest / "splice.c"
    with unit.open("wb") as stream:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", proc, "splice_words",
                        "vive_splice_words", "--trust-foreign-module", proc], stdout=stream, check=True)
    if role not in FROZEN and unit.read_text() != data("issued")[role]:
        raise ValueError(f"{role} compiler changed the historical emitted C")
    for name, path in (("splice", unit), ("marker", src / "marker.c")):
        subprocess.run([args.cc, *FLAGS, "-I", core / "runtime", "-c", path, "-o", dest / (name + ".o")], check=True)
    subprocess.run(["ar", "rcs", dest / "libsplice.a", dest / "splice.o", dest / "marker.o"], check=True)
    version = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    if not version.startswith("rustc 1.88.0 "):
        raise ValueError(f"the original stock splice uses Rust 1.88.0, found {version}")
    subprocess.run([args.rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker=" + args.cc,
                    src / "measure.rs", "-L", "native=" + str(dest), "-l", "static=splice", "-o", exe], check=True)
    receipt = {"source": source_revision, "issuer": issuer_revision, "rust": version,
               "historical_C_equal": role not in FROZEN, "build_seconds": (time.monotonic_ns() - started) / 1e9}
    (dest / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return exe


def cpp_actor(args):
    dest = args.cache / "actors/cpp"
    exe = dest / "client"
    if exe.is_file():
        return exe
    dest.mkdir(parents=True, exist_ok=True)
    text = CPP_SOURCE.read_text()
    begin = text.index('extern "C" bool cpp_vector_splice(')
    end = text.index("\n}", begin)
    body = text[begin:end].replace("    Word h = 7;", "    Word h = 7;\n    splice_mark(1);")
    finish = "    *out = finish(values, h);"
    body = body.replace(finish, "    std::vector<Word>{}.swap(donor);\n    splice_mark(0);\n" + finish)
    source = dest / "predicates.cpp"
    source.write_text('#include <cstdint>\nextern "C" bool splice_mark(std::uint64_t);\n' + text[:begin] + body + text[end:])
    marker = args.cache / "actors/after/marker.o"
    subprocess.run([args.cxx, "-std=c++20", "-O3", "-march=x86-64-v3", source, HERE / "cpp_client.cpp",
                    marker, "-Wl,-z,now", "-o", exe], check=True)
    return exe


def options(parser):
    parser.add_argument("--cache", type=lambda s: Path(s).resolve(),
                        default=Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "vive-bench/vector-splice-marks")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--core", type=Path, help="prepared matching historical issuer for the selected treatment")
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", choices=(*data("history"), "controls"))
    p.add_argument("--sources-only", action="store_true")
    options(p)
    args = p.parse_args()
    for role in roles(args.stage):
        source_tree(args, pins(role)[0])
        if not args.sources_only:
            print(actor(args, role))
    if args.stage == "controls" and not args.sources_only:
        print(cpp_actor(args))
