"""Replay bounded historical BTreeSet replacement and size-hint clocks and allocation ledgers."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, export, run


def replacement_digest(n, mode):
    scenario = mode % 8
    entries = {key: key + 100 for key in range(n)}
    h = 7
    mask = (1 << 64) - 1
    for i in range(n if scenario else 0):
        key = n // 2 if scenario == 2 else n + i if scenario == 3 or (scenario == 4 and i % 2) else (i * 2654435761 + 97) % n
        previous = entries.get(key)
        h = (33 * h + (previous is not None)) & mask
        if previous is not None:
            h = ((33 * h + key) * 33 + previous) & mask
        entries[key] = 90000 + i
    for key, payload in sorted(entries.items()):
        h = ((33 * h + key) * 33 + payload) & mask
    return h


def kernel(library, symbol):
    fn = getattr(ctypes.CDLL(str(library)), symbol)
    fn.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    fn.restype = ctypes.c_bool
    return fn


def measure(args, work):
    root = ROOT / "core/bench"
    clock = root / "owned-vector"
    replacement = args.history == "replacement"
    if replacement:
        source = root / "btree-order"
        procedure, filename, rust_symbol = "replace_clock", "keys.vive", "run_replace"
        modes = [0, 1, 2, 4, 8, 9, 10, 12]
    else:
        source = root / "btree-set-algebra"
        procedure, filename, rust_symbol = "hint_client_run", "algebra.vive", "run_hint_client"
        modes = [0, 20, 5, 25, 10, 30]
    symbols = {"vive": "vive_history", "rust": rust_symbol}
    unit, obj = work / "vive.c", work / "vive.o"
    export(args, source / filename, procedure, symbols["vive"], unit)
    cc = [args.cc, "-O3", "-std=c11"]
    run(*cc, "-DVIVE_OBSERVE=0", "-fPIC", "-I", args.runtime, "-c", unit, "-o", obj)
    suffix = ".dylib" if sys.platform == "darwin" else ".so"
    run(*cc, "-shared", obj, "-o", work / ("libvive" + suffix))
    rust = [args.rustc, "--edition=2021", "--crate-type=cdylib" if args.check_only else "--crate-type=cdylib,staticlib",
            "-Copt-level=3", "-Cpanic=abort", "--crate-name=stock", "--cfg", "vive_clock"]
    if not replacement:
        rust.extend(["--cfg", "vive_hint_clock"])
    run(*rust, source / "stock.rs", "--out-dir", work)
    functions = {name: kernel(work / ("lib" + ("stock" if name == "rust" else "vive") + suffix), symbol)
                 for name, symbol in symbols.items()}
    audited = not args.check_only and sys.platform.startswith("linux") and platform.libc_ver()[0] == "glibc"
    if not args.check_only:
        for name, symbol in symbols.items():
            objects = [obj] if name == "vive" else [work / "libstock.a", "-lpthread", "-ldl", "-lm"]
            run(*cc, "-DKERNEL=" + symbol, clock / "driver.c", *objects, "-o", work / (name + "-clock"))
            if audited:
                run(*cc, "-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", "-DALLOCATION_PAYLOAD_WORDS=1",
                    clock / "driver.c", clock / "alloc_audit.c", *objects, "-o", work / (name + "-audit"))
    rows = []
    for n in (0, 4, 64, 128):
        for mode in modes:
            observed = {}
            for name, fn in functions.items():
                out = ctypes.c_uint64()
                assert fn(n, mode, ctypes.byref(out))
                observed[name] = out.value
            assert observed["vive"] == observed["rust"]
            if replacement:
                assert observed["vive"] == replacement_digest(n, mode)
            row = dict(n=n, mode=mode, digest=observed["rust"])
            if not args.check_only:
                elapsed, allocations = {}, {}
                for name in symbols:
                    checksum, ns = map(int, run(work / (name + "-clock"), n, mode, args.calls).split())
                    assert checksum == (row["digest"] * args.calls) % (1 << 64)
                    elapsed[name] = ns
                    if audited:
                        proc = subprocess.run([work / (name + "-audit"), str(n), str(mode), "1"],
                                              text=True, capture_output=True, check=True)
                        counts = list(map(int, proc.stderr.split()))
                        assert int(proc.stdout.split()[0]) == row["digest"] and sum(counts[:3]) == counts[3]
                        if replacement:
                            assert counts[5] == n * (1 if mode % 8 == 0 else 2)
                        allocations[name] = dict(zip(("malloc", "calloc", "initial_realloc", "free", "resize", "eight_byte"), counts, strict=True))
                row.update(calls=args.calls, elapsed_ns=elapsed, allocations=allocations)
            rows.append(row)
    if audited and not replacement:
        by_cell = {(row["n"], row["mode"]): row["allocations"] for row in rows}
        for n in (0, 4, 64, 128):
            for mode in (0, 5, 10):
                assert by_cell[n, mode] == by_cell[n, mode + 20]
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("history", choices=("replacement", "hints"))
    p.add_argument("--compiler", type=Path, default=os.getenv("NATIVE_C", ROOT / "core/.lake/build/bin/nativeC"))
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    p.add_argument("--calls", type=int, default=4)
    p.add_argument("--check-only", action="store_true", help="compare all digests without starting the original clocks")
    args = p.parse_args()
    args.compiler = args.compiler.resolve()
    args.runtime = args.compiler.parents[3] / "runtime"
    if args.calls < 1:
        p.error("calls must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-btree-clock-") as tmp:
        print(json.dumps(dict(history=args.history, rustc=run(args.rustc, "--version").strip(),
                              rows=measure(args, Path(tmp).resolve()))))


if __name__ == "__main__":
    main()
