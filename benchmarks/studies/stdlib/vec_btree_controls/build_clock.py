"""Build the original checked Vec and BTree workers in both historical link layouts."""
from contextlib import redirect_stdout
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from prepare import HERE, ROOT, compiler, graph, issue

FLAGS = ["-O3", "-march=x86-64-v3"]
RUST_FLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort", "--cfg", "markers"]
SOURCE = HERE / "source"


def call(*args):
    subprocess.run(args, check=True, stdout=subprocess.DEVNULL)


def unique(args, name, directory):
    prepared = issue(args.cache, name, args.lake)
    graph_root, _ = graph(args.cache, name)
    original = SOURCE / "unique"
    shutil.copyfile(prepared / "word.c", directory / "selected.c")
    driver, padding = directory / "driver.o", directory / "padding.o"
    call(args.cc, *FLAGS, "-std=c11", "-c", original / "driver.c", "-o", driver)
    call(args.cc, "-c", SOURCE / "padding.S", "-o", padding)
    roles = ["vive", "cpp"] if name == "unique-production" else ["vive"]
    products = {} if name == "unique-production" else {k: v for k, v in build_family(args, "unique-production").items() if k.startswith("cpp/")}
    for role in roles:
        subject = directory / (role + ".o")
        if role == "vive":
            call(args.cc, *FLAGS, "-std=c11", "-I", directory, "-I", graph_root / "core/runtime",
                 "-c", original / "vive_subject.c", "-o", subject)
        else:
            call(args.cxx, *FLAGS, "-std=c++20", "-I", graph_root / "core/bench/vector-dedup-by",
                 "-c", original / "cpp_subject.cc", "-o", subject)
        for layout, objects in [("first", [driver, subject]), ("padded", [padding, subject, driver])]:
            exe = directory / (role + "-" + layout)
            call(args.cxx, *objects, "-o", exe)
            products[role + "/" + layout] = exe
    return products


def vec(args, name, directory):
    from marked import SPECS, locate
    driver, padding = directory / "driver.o", directory / "padding.o"
    call(args.cc, *FLAGS, "-std=c11", "-c", SOURCE / "vec/clock.c", "-o", driver)
    call(args.cc, "-c", SOURCE / "padding.S", "-o", padding)
    stock = locate(SPECS["mutable"]["rust"]).read_text()
    old = "let mut h = 231 + xatu_dedup_region(&mut vec, method);"
    instrumented = ("unsafe { xatu_clock_begin(); }\n    let count = xatu_dedup_region(&mut vec, method);\n"
                    "    unsafe { xatu_clock_end(); }\n    let mut h = 231 + count;")
    if stock.count(old) != 1:
        raise ValueError("the original Rust dedup timer site is absent")
    rust_source = directory / "stock.rs"
    rust_source.write_text('unsafe extern "C" { fn xatu_clock_begin(); fn xatu_clock_end(); }\n' + stock.replace(old, instrumented))
    roles = ("original", "selected", "rust") if name == "cursor" else ("vive", "stock", "no_slp")
    kinds = ("word", "owner") if name == "cursor" else ("word",)
    products = {}
    for kind in kinds:
        for role in roles:
            out = directory / (kind + "-" + role)
            out.mkdir(exist_ok=True)
            if role in ("rust", "stock", "no_slp"):
                obj = out / "stock.a"
                cfg = ["--cfg", "owned"] if kind == "owner" else []
                vectorize = ["-Cno-vectorize-slp"] if role == "no_slp" else []
                call(args.rustc, *RUST_FLAGS, *cfg, *vectorize, rust_source, "-o", obj)
            else:
                cohort = "mutable-before" if role == "original" else "mutable"
                unit = issue(args.cache, cohort, args.lake) / (kind + ".c")
                graph_root, _ = graph(args.cache, cohort)
                pattern = r"(?m)^(L[0-9]+:) if \(xatu_dedup_region\(([^\n]+?)\)\) goto (L[0-9]+); goto (L[0-9]+);$"
                clocked, n = re.subn(pattern, r"\1 {xatu_clock_begin(); bool success=xatu_dedup_region(\2); xatu_clock_end(); if(success)goto \3; goto \4;}", unit.read_text())
                if n != 1:
                    raise ValueError((cohort, kind, "the original C dedup timer site is absent"))
                checked = out / "clocked.c"
                checked.write_text("extern void xatu_clock_begin(void), xatu_clock_end(void);\n" + clocked)
                obj = out / "worker.o"
                call(args.cc, *FLAGS, "-std=c11", "-I", graph_root / "core/runtime", "-c", checked, "-o", obj)
            for layout, pre in (("first", []), ("padded", [padding])):
                exe = out / layout
                call(args.cc, *pre, driver, obj, "-pthread", "-ldl", "-lm", "-o", exe)
                products["/".join((kind, role, layout))] = exe
    return products


def tree(args, family, directory):
    from append_perf import digest
    from bulk_perf import build as ordered_build
    cohorts = {"spines": {"vive": "spines-current", "previous": "spines-previous"},
               "threaded": {"public": "tree-public", "threaded": "tree-threaded"}}[family]
    shapes = {"interleaved": (16384, 16384, 0), "equal": (16384, 16384, 1),
              "separate": (16384, 16384, 2), "one-source": (65536, 1, 1)} if family == "spines" else {
              "small": (32, 16, 0), "interleaved": (4096, 4096, 0),
              "equal": (16384, 16384, 1), "quarter": (16384, 4096, 3)}
    os.environ.update(CC=args.cc, CXX=args.cxx, RUSTC=args.rustc)
    programs = {}
    for role, name in cohorts.items():
        root, spec = graph(args.cache, name)
        issuer = compiler(args.cache, spec["issuer"], args.lake)
        os.environ["VIVE_STDLIB"] = str(root / "core/std")
        out = directory / role
        if not (out / "subjects.json").is_file():
            with redirect_stdout(sys.stderr):
                ordered_build(issuer, out, "append", shapes, digest, "ordered-append", 88031,
                              "Append with both input builds, ordered result reads and settlement outside the timer.",
                              source_core=root / "core", revisions=(spec["source"], spec["issuer"]))
        actual = json.loads((out / "subjects.json").read_text())
        for key, path in actual.items():
            implementation, layout = key.split("/")
            if implementation == "vive":
                implementation = role
            elif role not in ("vive", "public"):
                continue
            if family == "threaded":
                layout = layout.removeprefix("clock-")
            programs[implementation + "/" + layout] = Path(path)
    return programs


def build_family(args, family):
    directory = args.cache.resolve() / "clocks" / family
    directory.mkdir(parents=True, exist_ok=True)
    record = directory / "programs.json"
    with (directory / "build.lock").open("a") as locked:
        fcntl.flock(locked, fcntl.LOCK_EX)
        if record.is_file():
            return {k: Path(p) for k, p in json.loads(record.read_text()).items()}
        if family.startswith("unique-"):
            programs = unique(args, family, directory)
        elif family in ("cursor", "rust-slp"):
            programs = vec(args, family, directory)
        else:
            programs = tree(args, family, directory)
        record.write_text(json.dumps({k: str(p) for k, p in programs.items()}, indent=2) + "\n")
        return programs


def build(args, data):
    return build_family(args, args.family)
