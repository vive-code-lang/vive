"""Build all four release roles against the original marked heap or list consumer."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import build_compiler, lake_for
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

PINS = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed", "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
ORIGINAL = {"heap": "08bf8fe419754ad44b65d09c13ecca04a1e396d8", "list": "1393dad82da947daaa75b95851200bd603b2685f"}
DIRECTORY = {"heap": "core/bench/heap-storage", "list": "core/bench/linked-list"}
ENTRY = {"heap": ("probe.vive", "heap_iter_trace", "vive_heap_iter"), "list": ("clear_cost.vive", "clear_region", "vive_clear_region")}
COMMON = ROOT / "benchmarks/cases/stdlib/queues/std_queue_common"
EXTRA = HERE / "frozen"
OPT = ["-O3", "-march=x86-64-v3"]
WRAPS = ["malloc", "calloc", "realloc", "free"]
CXX_WRAPS = ["_Znwm", "_ZdlPv", "_ZdlPvm"]


def run(argv, **kwargs):
    subprocess.run(argv, check=True, **kwargs)


def fixtures(args, family):
    dest = args.cache / "inputs" / family
    with issuer_lock(dest):
        if not dest.is_dir():
            files = (["core/bench/heap-storage/iterator.rs", "core/bench/heap-storage/iterator_cost.c"] if family == "heap" else
                     ["core/bench/linked-list/clear_cost.rs", "core/bench/utf8-owned-bytes/meter.c"])
            archive(args.repo, ORIGINAL[family], files, dest)
    return dest / DIRECTORY[family]


def checked(args, family, role, out):
    issuer = role if role in PINS else "after"
    rev = PINS[issuer]
    core = args.issuers.get(issuer) or prepare_core(args.repo, args.cache, rev)
    if not (core / ".lake/build/bin/nativeC").is_file():
        with issuer_lock(core / ".lake/nativeC"):
            build_compiler(core, lake_for(core, args.lake))
    path, procedure, symbol = ENTRY[family]
    source = args.cache / "sources" / issuer / family
    with issuer_lock(source):
        if not (source / DIRECTORY[family] / path).is_file():
            restore_program(args.repo, rev, DIRECTORY[family] + "/" + path, source)
    if role == "empty":
        source = Path(shutil.copytree(source, out / "control-source"))
        apply_patch(source, EXTRA / "empty-heap-return.patch")
    entry = source / DIRECTORY[family] / path
    command = [core / ".lake/build/bin/nativeC", "export", entry, procedure, symbol]
    if family == "list":
        command.extend(["--trust-foreign-module", entry])
    unit = out / "unit.c"
    with unit.open("wb") as f:
        run(command, stdout=f)
    obj = out / "unit.o"
    includes = ["-I", core / "runtime"]
    if role == "guarded":
        runtime = out / "control-runtime"
        runtime.mkdir()
        shutil.copyfile(core / "runtime/vive_core.h", runtime / "vive_core.h")
        apply_patch(runtime, (EXTRA / "empty-buffer-release.patch").read_bytes())
        includes = ["-I", runtime, *includes]
    run([args.cc, *OPT, "-std=c11", *includes, "-c", unit, "-o", obj])
    return obj, symbol


def provider(args, family, role, inputs, out):
    if role in PINS or role in ("guarded", "empty"):
        return checked(args, family, role, out)
    if role == "cpp":
        source = COMMON / ("heap_iterator.cpp" if family == "heap" else "clear.cpp")
        symbol = "run_heap_iterator" if family == "heap" else "vive_clear_region"
        defs = [] if family == "heap" else ["-Drun_clear=vive_clear_region"]
        obj = out / "cpp.o"
        run([args.cxx, *OPT, "-std=c++20", *defs, "-c", source, "-o", obj])
        return obj, symbol
    source = inputs / "iterator.rs" if family == "heap" else EXTRA / "list_stock.rs"
    obj = out / "stock.a"
    run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3",
         source, "-o", obj], env=os.environ | {"VIVE_LIST_STOCK": str(inputs / "clear_cost.rs")})
    if family == "heap":
        run([args.rustc, "--edition=2021", "-O", inputs / "iterator.rs", "-o", out / "oracle"])
    return obj, "rust_heap_iter" if family == "heap" else "rust_list_clear"


def mark_client(args, family, role, inputs, out, obj, symbol, libs):
    if family == "heap":
        run([args.cc, *OPT, "-std=c11", "-Dvive_heap_iter=" + symbol, inputs / "iterator_cost.c", obj, *libs, "-o", out / "mark"])
    elif role != "rust":
        meter = out / "meter.o"
        run([args.cc, *OPT, "-std=c11", "-c", inputs.parent / "utf8-owned-bytes/meter.c", "-o", meter])
        objects = [obj, meter]
        if role == "cpp":
            bridge = out / "bridge.o"
            run([args.cc, *OPT, "-c", EXTRA / "list_marker.c", "-o", bridge])
            objects.append(bridge)
        run(["ar", "rcs", out / "libclear.a", *objects])
        extra = ["-Clink-arg=-lstdc++"] if role == "cpp" else []
        run([args.rustc, "--edition=2021", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", inputs / "clear_cost.rs",
             "-L", out, "-l", "static=clear", *extra, "-o", out / "mark"])


def products(args, family, role):
    inputs = fixtures(args, family)
    target = args.cache / "products" / family / role
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as temp:
                out = Path(temp)
                obj, symbol = provider(args, family, role, inputs, out)
                libs = {"cpp": ["-lstdc++"], "rust": ["-lpthread", "-ldl", "-lm"]}.get(role, [])
                mark_client(args, family, role, inputs, out, obj, symbol, libs)
                defs = ["-DHEAP=" + str(int(family == "heap")), "-DENTRY=" + symbol]
                wraps = [*WRAPS, *CXX_WRAPS] if role == "cpp" else WRAPS
                for audit in (False, True):
                    support = EXTRA / "owner_probe.c" if audit else COMMON / "region.c"
                    flags = ["-Wl,--wrap=" + name for name in wraps] if audit else []
                    if audit and role == "cpp":
                        flags.append("-DWRAP_CXX_ALLOC")
                    run([args.cc, *OPT, "-std=c11", *defs, "-DOWNERS=" + str(int(audit)), "-I", ROOT / "benchmarks/native",
                         EXTRA / "driver.c", support, obj, *flags, *libs, "-o", out / ("owners" if audit else "client")])
                out.rename(target)
    return target
