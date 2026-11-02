"""Issue each sparse-gap source and link both original driver placements."""
from functools import cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.public_core import git_files, value_compiler

SOURCE = HERE / "source"
ISSUERS = {
    "historical": "ad17a9362f2f5eafdc3f068468904a2ec9c7c051",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
ARMS = ("base", "compact", "split", "dispatch")
CHECKED = ("base", "bulk", "classified", "windows", "short", "mask", "compact", "split", "adaptive", "dispatch")
CAPACITY = (*ARMS, "adaptive")
KINDS = ("words", "owners")
LAYOUTS = ("driver-first", "kernel-first")
MASK = (1 << 64) - 1


@cache
def digest(kind, n, stride, cut, extra):
    """Fold each live word or two-word owner at its destination after insertion."""
    total = 17
    for index in range(n + extra):
        total = (total * 33) & MASK
        source = index if index < cut else index - extra
        if cut <= index < cut + extra or not stride or source & (stride - 1):
            continue
        total = (total + source + 11) & MASK
        if kind == "owners":
            total = (total * 33 + (source ^ 90)) & MASK
    return total


@cache
def capacity_digest(iterations, growth):
    state, capacity, live, result = 19, 16, 0, 0
    for i in range(iterations):
        state = (state * 1664525 + 1013904223) & MASK
        cut = state & 31
        if growth and not (i & 255):
            capacity += 1
            live += 1
            cut = 0
        result = (result * 33 + (cut <= capacity)) & MASK
    return (((result * 33 + capacity) & MASK) * 33 + live + 41) & MASK


def source_inputs(args):
    path = args.cache / "qualification" / "core" / "bench" / "deque-gap"
    if not (path.parent / "owned-vector" / "owner_trace.h").is_file():
        files = ["core/bench/deque-gap/" + name for name in ("check.py", "audit.c", "sparse.vive")]
        files.append("core/bench/owned-vector/owner_trace.h")
        git_files(args.repo, ISSUERS["historical"], files, args.cache / "qualification")
    return path


def prepare(args, stage):
    if args.products:
        return args.products / stage
    out = args.cache / "products" / stage
    receipt = out / "build.json"
    if receipt.is_file():
        return out
    out.mkdir(parents=True, exist_ok=True)
    core = value_compiler(args.repo, ISSUERS[stage], args.cache / "issuers", args.lake,
                          getattr(args, stage + "_core"), targets=("nativeC",))
    native = core / ".lake/build/bin/nativeC"
    env = dict(os.environ, VIVE_STDLIB=str(core / "std"))
    flags = ["-O3", "-march=x86-64-v3"]
    commands = []

    def run(command, **options):
        commands.append(list(map(str, command)))
        child = subprocess.run(command, capture_output=True, env=env, **options)
        if child.returncode:
            raise RuntimeError(f"{commands[-1]}\n{child.stderr.decode()}")
        return child.stdout

    def link(folder, kind, symbol, obj):
        driver = folder / (kind + "-driver.o")
        run([args.cc, *flags, "-std=c11", "-DKERNEL=" + symbol, "-c", SOURCE / "driver.c", "-o", driver])
        forced = ["-Wl,-u," + symbol] if obj.suffix == ".a" else []
        libraries = ["-ldl", "-lpthread", "-lm"] if obj.suffix == ".a" else []
        linker = args.cc if symbol.startswith("vive_") else args.cxx
        for layout, pair in zip(LAYOUTS, ((driver, obj), (obj, driver))):
            run([linker, *forced, *pair, *libraries, "-o", folder / (kind + "-" + layout)])

    gate_sources = source_inputs(args)
    for arm in (*CHECKED, "unmasked"):
        folder = out / arm
        folder.mkdir(exist_ok=True)
        operator = (SOURCE / ("compact.vive" if arm == "unmasked" else arm + ".vive")).read_text()
        if arm == "unmasked":
            operator = operator.replace("  and bits bits bit\n", "")
        if stage == "after":
            operator = "".join(line for line in operator.splitlines(keepends=True) if line.strip() != "import storage")
        (folder / "sparse_gap.vive").write_text(operator)
        if arm in (*ARMS, "unmasked"):
            gate = folder / "boundaries"
            gate.mkdir(exist_ok=True)
            gate_source = (gate_sources / "sparse.vive").read_text().replace("../../std/sparse_gap.vive", "../sparse_gap.vive")
            if stage == "after":
                gate_source = "".join(line for line in gate_source.splitlines(keepends=True) if line.strip() != "import storage")
            (gate / "sparse.vive").write_text(gate_source)
            (gate / "unit.c").write_bytes(run([native, "export", gate / "sparse.vive", "gap_trace", "vive_probe"]))
            gate_flags = ["-O2", "-I", core / "runtime", "-I", gate]
            run([args.cc, *gate_flags, gate_sources / "audit.c", "-o", gate / "ordinary"])
            if args.sanitizer_cc:
                run([args.sanitizer_cc, *gate_flags, "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                     gate_sources / "audit.c", "-o", gate / "sanitizer"])
        if arm == "unmasked":
            continue
        for kind in KINDS:
            fixture = folder / (kind + ".vive")
            shutil.copyfile(SOURCE / fixture.name, fixture)
            symbol = "vive_" + kind
            unit = folder / (arm + "-" + kind + ".c")
            unit.write_bytes(run([native, "export", fixture, "gap_lifecycle", symbol]))
            obj = folder / (arm + "-" + kind + ".o")
            run([args.cc, *flags, "-std=c11", "-DVIVE_OBSERVE=0", "-I", core / "runtime", "-c", unit, "-o", obj])
            link(folder, kind, symbol, obj)
        if arm not in CAPACITY:
            continue
        loop = folder / "reserve_loop.vive"
        shutil.copyfile(SOURCE / loop.name, loop)
        unit = folder / "loop.c"
        unit.write_bytes(run([native, "export", loop, "gap_loop", "vive_gap_loop"]))
        run([args.cc, *flags, "-DVIVE_OBSERVE=0", "-DKERNEL=vive_gap_loop", "-I", core / "runtime",
             SOURCE / "capacity/driver.c", unit, "-o", folder / "capacity"])

    for role, src in (("cpp", "controls.cpp"), ("sized", "owned_layout.cpp"), ("rust", "control.rs")):
        folder = out / role
        folder.mkdir(exist_ok=True)
        if role == "rust":
            obj = folder / "control.a"
            run([args.rustc, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
                 "--crate-type=staticlib", SOURCE / src, "-o", obj])
        else:
            obj = folder / "control.o"
            run([args.cxx, *flags, "-std=c++20", "-c", SOURCE / src, "-o", obj])
        for kind in KINDS:
            symbol = ("cpp_sized" if kind == "owners" else "cpp_words") if role == "sized" else role + "_" + kind
            link(folder, kind, symbol, obj)
        if role == "sized":
            link(folder, "optional", "cpp_optional_sized", obj)
    receipt.write_text(json.dumps(dict(issuer=ISSUERS[stage], commands=commands), indent=2) + "\n")
    return out
