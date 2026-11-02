#!/usr/bin/env python3
"""Re-emit the independent named Defra policy pair and run its original refusal-sentinel oracle."""
import argparse
import ctypes as ct
import itertools
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parents[3]
ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
sys.path.insert(0, str(TOOLS))
from benchmarks.studies.surface.core_export import core_exporter
from benchmarks.studies.defradb.fifo_build import git_archive

CANDIDATE = "4cbe835bfb9e56c00a54b55aebb613c97c282fee"
ISSUER = "7bbbf84e1cd371e71c670323aefbe21c4d4b50ad"
JOIN = Path(__file__).resolve().parent / "artifacts/named-peer/composed.vive"
MODULES = {"array": "array_compatible", "stream": "doc_stream_action"}
SENTINEL = 0xdeadbeef


def expected(kind, actual, event, inner):
    if kind > 255 or actual > 255 or event > 4 or inner > 1:
        return False, SENTINEL
    compatible = kind == actual or (kind == 8 and actual in (4, 6)) or (kind == 6 and actual in (4, 8))
    action = 0 if event < 2 else (2 if event == 4 or inner == 0 else 1)
    return True, 4 * compatible + action


def emit_modules(candidate, mode, directory):
    for output, entry in MODULES.items():
        policy = candidate / "ports/defradb/surface" / (entry + ".vive")
        subprocess.run([sys.executable, candidate / "surface/vive", "emit-core-export", policy, "--entry", entry,
                        "--export-name", entry, "--calls", mode, "--output", directory / (output + ".vive")],
                       check=True, stdout=sys.stderr)
    source = directory / "composed.vive"
    shutil.copyfile(JOIN, source)
    return source


def native(cc, unit, core, inputs):
    library = unit.parent / (Path(cc).name + ".so")
    subprocess.run([cc, "-O2", "-shared", "-fPIC", "-I", core / "runtime", unit, "-o", library], check=True)
    binary = ct.CDLL(str(library))
    call = binary.vive_composed_actions
    call.argtypes, call.restype = [ct.c_uint64] * 4 + [ct.POINTER(ct.c_uint64)], ct.c_bool
    refused = 0
    for row in inputs:
        result = ct.c_uint64(SENTINEL)
        answer = call(*row, ct.byref(result)), result.value
        if answer != expected(*row):
            raise ValueError((cc, row, answer, expected(*row)))
        refused += not answer[0]
    return {"calls": len(inputs), "refused": refused}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issuer-core", type=Path)
    p.add_argument("--candidate", type=Path, help="prepared 4cbe835bf checkout with Surface and the two Defra modules")
    p.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-surface-peer")
    p.add_argument("--lake")
    p.add_argument("--original", action="store_true", help="all 450 frozen caller inputs on both compilers and modes")
    p.add_argument("--reference-products", type=Path, help="optionally compare the two retained named input graphs and original C")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    core, exporter = core_exporter(args, ISSUER, "named-peer", ROOT)
    rows = list(itertools.product((4, 6, 8, 255, 256), (4, 6, 8, 255, 256), range(6), range(3)))
    if not args.original:
        rows = rows[::19]
    results = {}
    with tempfile.TemporaryDirectory(prefix="vive-named-peer-") as scratch:
        work = Path(scratch)
        candidate = args.candidate
        if not candidate:
            candidate = work / "candidate"
            git_archive(ROOT, CANDIDATE, candidate, "surface", "ports/defradb/surface")
        for mode in ("inline", "shared"):
            directory = work / mode
            directory.mkdir()
            source = emit_modules(candidate, mode, directory)
            unit = directory / "composed.c"
            with unit.open("wb") as out:
                subprocess.run([*exporter, "export", source, "composed", "vive_composed_actions"], cwd=core,
                               env=os.environ | {"VIVE_STDLIB": str(core / "std")}, check=True, stdout=out)
            literal = None
            if args.reference_products:
                retained = args.reference_products / mode / "named"
                literal = {p.name: p.read_bytes() == (retained / p.name).read_bytes()
                           for p in (source, unit, directory / "array.vive", directory / "stream.vive")}
                if not all(literal.values()):
                    raise ValueError((mode, literal))
            results[mode] = {"generated_c_bytes": unit.stat().st_size, "original_c_bytes": 7370,
                             "literal_products": literal, "native": {cc: native(cc, unit, core, rows) for cc in ("clang", "gcc")}}
    result = {"study": "surface-named-peer-artifacts", "issuer": ISSUER, "candidate": CANDIDATE,
              "host": platform.machine(), "original": args.original, "rows": results}
    body = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(body)
    else:
        print(body, end="")


if __name__ == "__main__":
    main()
