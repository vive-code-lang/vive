#!/usr/bin/env python3
"""Replay the checked 32-key reserved-map lifecycle with its three historical controls."""
import argparse
from dataclasses import asdict
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.catalog import Case
from benchmarks.measure import host, invoke, sample


def run(args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def compile_libraries(work, current, before, lake):
    suites = ROOT / "core/bench"
    originals = suites / "collections"
    optimizer = suites / "optimizer"
    cc, cxx, rustc = (os.getenv(env, default) for env, default in
                       (("CC", "clang"), ("CXX", "clang++"), ("RUSTC", "rustc")))
    darwin = platform.system() == "Darwin"
    arch = "-mcpu=native" if platform.machine().lower() in ("arm64", "aarch64") else "-march=native"
    shared = "-dynamiclib" if darwin else "-shared"
    suffix = ".dylib" if darwin else ".so"
    opt = ["-O3", arch, "-fPIC"]
    rust = ["--edition=2021", "--crate-type=cdylib", "-Copt-level=3", "-Cpanic=abort",
            "-Ctarget-cpu=native", "-Ccodegen-units=1"]
    adapter = optimizer / "workloads/collection-adapter.c"
    table = optimizer / "map"
    generators = runpy.run_path(str(originals / "run.py"))
    program = generators["source"](work, "map_reserved")
    driver = work / "driver"
    run([cxx, "-std=c++17", *opt, "-I", ROOT / "benchmarks/native", ROOT / "benchmarks/native/driver.cpp",
         HERE / "map_lifecycle.cpp", *([] if darwin else ["-ldl"]), "-o", driver])
    product = {"driver": str(driver), "arms": {}}
    compilers = {"after": current}
    if before:
        compilers["before"] = before
    for arm, core in compilers.items():
        folder = work / arm
        folder.mkdir(exist_ok=True)
        emitted = folder / "collection.c"
        compile_adapter = adapter
        options = []
        storage_directive = "import storage" in (core / "std/bit_reader_le.vive").read_text().splitlines()
        if storage_directive:
            # This release exposes the checked frame through its CLI's layout.
            # Its original collection adapter takes these same three values.
            program_c = subprocess.check_output([core / ".lake/build/bin/nativeC", program], text=True, cwd=core)
            emitted.write_text(program_c)
            entry = re.search(r"bool ok = (procedure_\d+)\(rows, words\)", program_c)[1]
            slots = re.search(r"uint64_t words\[(\d+)\];", program_c)[1]
            mask = re.search(r"char yes\[\] = \{([^}]+)\}", program_c)[1].split(", ")
            digest, = (i for i, bit in enumerate(mask) if bit == "1")
            options = [f"-DENTRY={entry}", f"-DSLOTS={slots}", f"-DDIGEST={digest}"]
            compile_adapter = folder / "collection-adapter.c"
            compile_adapter.write_bytes(subprocess.check_output(
                ["git", "-C", core, "show", "HEAD:core/bench/optimizer/workloads/collection-adapter.c"]))
        else:
            frame = core / ".lake/build/bin/optimizerFrame"
            if not lake and not frame.is_file():
                raise SystemExit(f"Build optimizerFrame in {core} with lake build optimizerFrame.")
            compiler = ([lake, "env", "lean", "--run", "bench/optimizer/FrameEntry.lean"] if lake else [frame])
            with emitted.open("wb") as stream:
                run([*compiler, program, "main"], cwd=core, stdout=stream)
        lib = folder / ("map" + suffix)
        run([cc, shared, *opt, "-std=c11", "-pthread", "-I", core / "runtime", "-I", folder,
             "-DVIVE_COLLECTION", *options, compile_adapter, core / "runtime/runtime.c", "-o", lib])
        product["arms"][arm] = {"symbol": "collection", "library": str(lib)}
    cpp = work / ("cpp" + suffix)
    wrapper = work / "cpp-adapter.o"
    run([cc, *opt, "-std=c11", "-I", current / "runtime", "-DREF=run_map_reserved", "-c",
         adapter, "-o", wrapper])
    run([cxx, shared, *opt, "-std=c++20", originals / "containers.cpp", wrapper, "-o", cpp])
    product["arms"]["cpp"] = {"symbol": "collection", "library": str(cpp)}
    for arm, source in [("rust", originals / "containers.rs"), ("matched_rust", table / "map.rs")]:
        lib, facade = work / (arm + suffix), work / (arm + ".rs")
        if arm == "rust":
            implementation = "*out = original::run_map_reserved(n); true"
            link = []
            declarations = ""
        else:
            implementation = "matched_adapter(n, out)"
            declarations = 'extern "C" { fn matched_adapter(n: usize, out: *mut u64) -> bool; }\n'
            link = []
            for name, src, flags in [("runtime", current / "runtime/runtime.c", []),
                                    ("matched", table / "adapter.c", ["-Dcollection=matched_adapter"])]:
                obj = work / (name + ".o")
                run([cc, *opt, "-std=c11", "-I", current / "runtime", *flags, "-c", src, "-o", obj])
                link += ["-Clink-arg=" + str(obj)]
        facade.write_text(f'#[path={json.dumps(str(source))}] mod original;\n' + declarations +
                          '#[no_mangle]\npub unsafe extern "C" fn collection(n: usize, out: *mut u64) -> bool {\n'
                          f'    {implementation}\n}}\n')
        run([rustc, *rust, facade, *link, "-o", lib])
        product["arms"][arm] = {"symbol": "collection", "library": str(lib)}
    return product


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    parser.add_argument("--before-core", type=Path, help="compare a second Core checkout and its built optimizerFrame")
    parser.add_argument("--lake", help="run FrameEntry.lean from the checkout through this Lake interpreter")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--check", action="store_true", help="verify each full lifecycle without timing")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--blocks", type=int, default=8)
    args = parser.parse_args()
    core = args.core.resolve()
    before = args.before_core.resolve() if args.before_core else None
    with tempfile.TemporaryDirectory(prefix="vive-reserved-map-") as temp:
        work = args.out.resolve() if args.out else Path(temp).resolve()
        work.mkdir(parents=True, exist_ok=True)
        case = Case("map-reserved-32", "map", "32", "key lifecycle", 32, 32)
        product = compile_libraries(work, core, before, args.lake)
        for arm in product["arms"]:
            invoke(product, arm, case, 0, 20261102)
        revisions = {name: subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
                     for name, path in (("after", core), ("before", before)) if path}
        report = {"study": "reserved eight-lane word map", "keys": 32, "arms": list(product["arms"]),
                  "revisions": revisions, "host": host(args.cpu)}
        if not args.check:
            report["measurement"] = sample(case, product, args.blocks, 3, 20261102)
        text = json.dumps(report, indent=2) + "\n"
        if args.out:
            build = {"cases": [asdict(case)], "products": {case.kernel: product}}
            (work / "build.json").write_text(json.dumps(build, indent=2) + "\n")
            (work / "map.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
