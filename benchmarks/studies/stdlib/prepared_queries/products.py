"""Build the original prepared container adapters and link marked query observers."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / "core"
DEQUE = CORE / "bench/deque-range/resident"
SLICE = CORE / "bench/slice-match/query-only"
AUDIT = CORE / "bench/owned-vector"
sys.path.insert(0, str(ROOT))


def call(argv, *, cwd=None):
    p = subprocess.run(list(map(str, argv)), cwd=cwd, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(f"{argv}\n{p.stderr or p.stdout}")
    return p.stdout.strip()


def write_bindings(folder, workers):
    unit = (folder / "unit.c").read_text()
    scalar_inputs = {"MAKE": (1, 2), "TRAVERSE": (1,), "QUERY": (2,)}
    lines = []
    for key, symbol in workers.items():
        if key not in scalar_inputs:
            lines.append(f"#define {key} {symbol}")
            continue
        signature = re.search(r"static inline (?:bool|int) " + symbol + r"\(([^)]*)\)", unit)[1].split(", ")
        args = [f"x{i}" for i in range(len(signature))]
        values = [f"*({arg})" if i in scalar_inputs[key] and signature[i] == f"uint64_t a{i}" else f"({arg})"
                  for i, arg in enumerate(args)]
        lines.append(f"#define {key}({','.join(args)}) {symbol}({','.join(values)})")
    (folder / "bindings.h").write_text("\n".join(lines) + "\n")


def prepare(cores, directory, kinds, lake, jobs):
    from benchmarks.build import lake_for
    directory.mkdir(parents=True, exist_ok=True)
    metadata = {}
    for arm, core in cores.items():
        core = core.resolve()
        compiler = core / ".lake/build/bin/nativeC"
        launcher = lake_for(core, lake)
        if not compiler.is_file():
            call([launcher, "build", "nativeC"], cwd=core)
        runtime = directory / arm / "runtime"
        runtime.parent.mkdir()
        shutil.copytree(core / "runtime", runtime)
        resolver = core / "bench/slice-match/query-only/Worker.lean"
        legacy = not (runtime / "vive_core.h").is_file()

        def export(kind):
            folder = directory / arm / kind
            folder.mkdir()
            ring = kind.startswith("range_")
            payload = kind.split("_")[1]
            entry = kind if ring else "match_" + payload
            source = DEQUE / "workload.vive" if ring else SLICE.parent / "workload.vive"
            if legacy:
                wrapper = folder / "entry.vive"
                wrapper.write_text("import storage\nimport " + os.path.relpath(source, folder) + "\n")
                source = wrapper
            unit = call([compiler, "export", source, entry, "vive_" + entry], cwd=core)
            (folder / "unit.c").write_text(unit + "\n")
            names = {"MAKE": "make_" + payload, "TRAVERSE": "traverse", "RELEASE": "release"} if ring else {"QUERY": "query"}
            workers = {macro: call([launcher, "env", "lean", "--run", resolver, source, entry, proc], cwd=core)
                       for macro, proc in names.items()}
            if ring:
                signature = re.search(r"static inline (?:bool|int) " + workers["MAKE"] +
                                      r"\((vv_type_\d+) \*restrict a0,", unit)
                workers["RING"] = signature[1]
            write_bindings(folder, workers)
            if ring:
                (folder / "ring.h").write_text('#include "bindings.h"\n')
            return kind, workers

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            bindings = dict(pool.map(export, kinds))
        metadata[arm] = {"revision": call(["git", "-C", core, "rev-parse", "HEAD"]), "bindings": bindings}
    (directory / "issuers.json").write_text(json.dumps(metadata, indent=2) + "\n")
    return metadata


def build(prepared, out, kinds, arms, args):
    issuers = json.loads((prepared / "issuers.json").read_text())
    out.mkdir(parents=True, exist_ok=True)
    cc = [args.cc, "-O3", "-std=c11", "-march=x86-64-v3"]
    cxx = [args.cxx, "-O3", "-std=c++20", "-march=x86-64-v3"]
    rust = [args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
    call([*cc, "-DOWNED_AUDIT_HEAP", "-c", AUDIT / "alloc_audit.c", "-o", out / "audit.o"])
    call([*cc, "-DQUERY_HEAP", "-DOWNED_AUDIT_HEAP", "-I", AUDIT, "-c", HERE / "driver.c", "-o", out / "heap-driver.o"])
    call([*cc, "-c", HERE / "driver.c", "-o", out / "ir-driver.o"])

    def compile_arm(task):
        kind, arm = task
        fixture = DEQUE if kind.startswith("range_") else SLICE
        owner = kind.endswith("_owner")
        stem = f"{kind}-{arm}"
        obj = out / (stem + ".o")
        linker = args.cc
        if arm in issuers:
            folder = prepared / arm / kind
            call([*cc, "-DVIVE_OBSERVE=0", f"-DOWNER={int(owner)}", "-include", folder / "bindings.h",
                  "-I", prepared / arm / "runtime", "-I", folder, "-c", fixture / "fixture.c", "-o", obj])
        elif arm == "rust":
            obj = out / (stem + ".a")
            call([*rust, *(["--cfg", "owner"] if owner else []), fixture / "stock.rs", "-o", obj])
        else:
            linker = args.cxx
            call([*cxx, f"-DOWNER={int(owner)}", "-c", fixture / "stock.cpp", "-o", obj])
        for observer in ("heap", "ir"):
            inputs = [out / (observer + "-driver.o"), obj]
            if observer == "heap":
                inputs.append(out / "audit.o")
            call([linker, *inputs, "-pthread", "-lm", "-ldl", "-o", out / (stem + "-" + observer)])

    tasks = [(k, a) for k in kinds for a in arms if a != "cpp" or k.startswith("query_")]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(compile_arm, tasks))
    metadata = {"issuers": issuers, "cc": call([args.cc, "--version"]).splitlines()[0],
                "cxx": call([args.cxx, "--version"]).splitlines()[0], "rustc": call([args.rustc, "--version"]),
                "cflags": cc[1:], "cxxflags": cxx[1:], "rustflags": rust[1:], "products": tasks}
    (out / "products.json").write_text(json.dumps(metadata, indent=2) + "\n")
    return metadata
