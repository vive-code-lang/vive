"""Replay ordered auxiliary first results and bounded Rust76 MemoryNodeStore callback histories."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, export, run

HERE = ROOT / "core/bench/btree-bounds"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2] / "cases"))
import aux_check
import aux_study
from defra_release import rust_command


def first_rows(args, work, rust_oracle):
    unit, client = work / "first.c", work / "first"
    export(args, HERE / "aux.vive", "aux_first", "vive_aux_first", unit)
    run(args.cc, "-O2", "-std=c11", "-I", args.runtime, unit, HERE / "aux_host.c", "-o", client)
    rows, prefixes = next((rows, prefixes) for rows, prefixes in aux_check.datasets() if len(rows) >= 8)
    wire = b"".join(bytes([tag, len(key), len(value)]) + key + value for tag, key, value in rows)
    residents = {(tag, key): value for tag, key, value in rows}
    native, oracle, expected, refusals = [], [], [], []
    for tag in (0, 1, 2, 255):
        for prefix in prefixes[::3]:
            match = next(((k, residents[t, k]) for t, k in sorted(residents) if tag == t and k.startswith(prefix)), None)
            image = bytes([len(match[0]), len(match[1])]) + match[0] + match[1] if match else b""
            line = f"{aux_check.hexfield(wire)} {aux_check.hexfield(prefix)} {tag}"
            native.append(line + " " + str(len(image)))
            oracle.append(line)
            expected.append(aux_check.hexfield(image))
            if image:
                refusals.append(line + " " + str(len(image) - 1))
    refusals.extend(["00 - 0 16", "02030061 - 2 16", "- - 256 16"])
    actual = run(client, stdin="\n".join(native + refusals) + "\n").splitlines()
    assert actual == expected + ["ERR"] * len(refusals)
    if rust_oracle:
        assert run(rust_oracle, stdin="\n".join(oracle) + "\n").splitlines() == expected
    return {"first_results": len(expected), "refusals": len(refusals)}


def run_sweep(args, work):
    archived = run("git", "-C", ROOT, "show", "ac0629bab:core/bench/btree-bounds/aux.vive")
    # This revision includes the full callback client. Resolve its two stdlib imports in the current checkout.
    for name in ("btree", "packed_bytes"):
        archived = archived.replace("../../std/" + name + ".vive", os.path.relpath(ROOT / ("core/std/" + name + ".vive"), work), 1)
    source, unit, obj, lib = work / "aux.vive", work / "sweep.c", work / "sweep.o", work / "sweep.so"
    source.write_text(archived)
    export(args, source, "aux_sweep", "vive_aux_sweep", unit)
    run(args.cc, "-O3", "-std=c11", "-fPIC", "-I", args.runtime, "-c", unit, "-o", obj)
    run(args.cc, "-shared", obj, "-o", lib)
    fn = ctypes.CDLL(str(lib)).vive_aux_sweep
    fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p,
                   ctypes.c_size_t, ctypes.c_uint64, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    fn.restype = ctypes.c_bool
    rust_oracle, rust_clock = None, None
    if args.linked:
        rust_oracle, rust_clock = work / "rust-first", work / "rust-clock"
        run(*rust_command(args.rustc, args.target, args.db_build, ("futures",)), HERE / "aux_oracle.rs", "-o", rust_oracle)
        run(*rust_command(args.rustc, args.target, args.db_build, ("bytes", "futures"), ["-Clink-arg=" + str(obj)]),
            HERE / "aux_clock.rs", "-o", rust_clock)
    result = first_rows(args, work, rust_oracle)
    histories = []
    for width, payload, common in [(0, 8, 0), (1, 8, 0), (16, 8, 0), (16, 64, 32)]:
        cell = aux_study.corpus(work, 96, width, payload, common)
        rows, queries = [work / (cell["stem"] + ext) for ext in (".rows", ".queries")]
        records, probes = rows.read_bytes(), queries.read_bytes()
        scratch = ctypes.create_string_buffer(cell["scratch"])
        for arm in (0, 1):
            out = ctypes.c_uint64()
            assert fn(records, len(records), probes, len(probes), scratch, len(scratch),
                      cell["passes"], arm, ctypes.byref(out)) and out.value == cell["result"]
        record = {k: cell[k] for k in ("stem", "callbacks", "passes", "result")}
        if rust_clock:
            record["elapsed_ns"] = {}
            for arm in ("range", "reseek", "store", "direct"):
                ns, folded = map(int, run(rust_clock, arm, rows, queries, cell["scratch"], cell["passes"], args.calls, cell["result"]).split())
                assert folded == (cell["result"] * args.calls) % (1 << 64)
                record["elapsed_ns"][arm] = ns
        histories.append(record)
    result.update(linked_rust76=args.linked, histories=histories)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", type=Path, default=os.getenv("NATIVE_C", ROOT / "core/.lake/build/bin/nativeC"))
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--linked", action="store_true", help="link the actual Linux Rust76 release Cargo artifacts and run the original callback clocks")
    p.add_argument("--rustc", type=Path, default=os.getenv("VIVE_DEFRA_RUSTC"))
    p.add_argument("--target", type=Path, default=os.getenv("VIVE_DEFRA_TARGET"))
    p.add_argument("--db-build", default=os.getenv("VIVE_DEFRA_DB_BUILD"))
    p.add_argument("--calls", type=int, default=4)
    args = p.parse_args()
    if args.linked and not (args.rustc and args.target and args.db_build):
        p.error("--linked needs the Rust76 release --rustc, --target and --db-build or their VIVE_DEFRA_* environment variables")
    if args.calls < 1:
        p.error("calls must be positive")
    args.compiler = args.compiler.resolve()
    args.runtime = args.compiler.parents[3] / "runtime"
    with tempfile.TemporaryDirectory(prefix="vive-aux-store-") as tmp:
        print(json.dumps(run_sweep(args, Path(tmp).resolve())))


if __name__ == "__main__":
    main()
