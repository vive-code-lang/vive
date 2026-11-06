#!/usr/bin/env python3
"""Measure the linked Rust wrappers for two separately exported and one composed Defra policy."""
import argparse
import ctypes
import itertools
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from contextlib import nullcontext
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(TOOLS))
from benchmarks.build import lake_for
from benchmarks.studies.surface.named_peer import CANDIDATE, MODULES, emit_modules, expected, native
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, rust_interface

ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
HISTORICAL = "c0364581fb5185861e797878245af33db96ee5b2"
HOST = Path(__file__).parent / "artifacts/named-peer/host.rs"
WRAPPERS = ("rust_composed", "rust_split")


def wrapper_calls(library, inputs):
    binary = ctypes.CDLL(str(library))
    rows = []
    for name in WRAPPERS:
        call = getattr(binary, name)
        call.argtypes = [ctypes.c_uint64] * 4 + [ctypes.POINTER(ctypes.c_uint64)]
        call.restype = ctypes.c_bool
        results = []
        for words in inputs:
            value = ctypes.c_uint64(0xdeadbeef)
            observed = call(*words, ctypes.byref(value)), value.value
            if observed != expected(*words):
                raise ValueError((name, words, observed, expected(*words)))
            results.append(observed)
        rows.append(results)
    return {name: values for name, values in zip(WRAPPERS, rows, strict=True)}


def measure(args, core, candidate, mode, directory, inputs):
    directory.mkdir(parents=True, exist_ok=True)
    graph = emit_modules(candidate, mode, directory)
    env = os.environ | {"VIVE_STDLIB": str(core / "std")}
    exporter, _, link = rust_interface(core)
    modules = {}
    for leaf, entry in {**MODULES, "composed": "composed"}.items():
        unit = directory / (leaf + ".rs")
        with unit.open("wb") as out:
            subprocess.run([exporter, "export", directory / (leaf + ".vive"), entry],
                           cwd=core, env=env, stdout=out, check=True)
        modules[leaf] = unit.stat().st_size
    shutil.copyfile(HOST, directory / "host.rs")
    library = directory / "rust-actions.so"
    subprocess.run([args.rustc, *link, "--edition=2021", "--crate-type=cdylib", "-C", "opt-level=3", "-C",
                    "codegen-units=1", "-C", "panic=abort", directory / "host.rs", "-o", library], check=True)
    observed = wrapper_calls(library, inputs)
    symbols = subprocess.check_output(["nm", "-D", "--defined-only", "--print-size", library], text=True)
    linked = {line.split()[-1]: int(line.split()[1], 16) for line in symbols.splitlines()
              if line.split()[-1] in WRAPPERS}
    unit = directory / "composed.c"
    with unit.open("wb") as out:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", graph, "composed", "vive_composed_actions"],
                       cwd=core, env=env, stdout=out, check=True)
    controls = {cc: native(cc, unit, core, inputs) for cc in (args.cc, args.gcc)}
    literal = {}
    if args.reference_products:
        refs = args.reference_products
        for name in (*MODULES, "composed"):
            literal[name + ".vive"] = (directory / (name + ".vive")).read_bytes() == (
                refs / "inputs" / mode / "named" / (name + ".vive")).read_bytes()
            literal[name + ".rs"] = (directory / (name + ".rs")).read_bytes() == (
                refs / "public-c036" / mode / (name + ".rs")).read_bytes()
        literal["composed.c"] = unit.read_bytes() == (refs / "inputs" / mode / "named/composed.c").read_bytes()
        if not all(literal.values()):
            raise ValueError((mode, literal))
    rows = [dict(words=list(words), expected=list(expected(*words)),
                 rust={name: list(observed[name][i]) for name in WRAPPERS}) for i, words in enumerate(inputs)]
    (directory / "rows.json").write_text(json.dumps(rows, separators=(",", ":")) + "\n")
    return dict(rows=len(inputs), refusals=sum(not row["expected"][0] for row in rows),
                rust_calls=2 * len(inputs), c_calls=sum(c["calls"] for c in controls.values()),
                module_bytes=modules, linked_wrapper_bytes=linked, c_controls=controls, original_products=literal)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issuer-core", type=Path, help="prepared source-built c0364581 Core")
    p.add_argument("--candidate", type=Path, help="prepared public 4cbe835bf Surface and Defra source")
    p.add_argument("--cache", type=Path, default=Path("/tmp/vive-named-rust-peer"))
    p.add_argument("--lake")
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--gcc", default="gcc")
    p.add_argument("--original", action="store_true", help="all 450 independent inputs in each mode")
    p.add_argument("--reference-products", type=Path, help="optional original public-c036-replay extraction")
    p.add_argument("--artifacts", type=Path)
    args = p.parse_args()
    if sys.platform != "linux":
        p.error("The original dynamic-symbol footprint requires Linux nm and ELF.")
    core = args.issuer_core or prepare_core(ROOT, args.cache, HISTORICAL)
    core = core.resolve()
    _, target, _ = rust_interface(core)
    with issuer_lock(core / ".lake/build/bin" / target):
        if not all((core / ".lake/build/bin" / name).is_file() for name in {target, "nativeC"}):
            subprocess.run([lake_for(core, args.lake), "build", *sorted({target, "nativeC"})], cwd=core, check=True)
    inputs = list(itertools.product((4, 6, 8, 255, 256), (4, 6, 8, 255, 256), range(6), range(3)))
    if not args.original:
        inputs = inputs[::19]
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix="vive-rust-peer-")) as name:
        out = Path(name).resolve()
        out.mkdir(parents=True, exist_ok=True)
        candidate = args.candidate or out / "candidate"
        if not args.candidate:
            candidate.mkdir(exist_ok=True)
            archive(ROOT, CANDIDATE, ["surface", "ports/defradb/surface"], candidate)
        rows = {mode: measure(args, core, candidate, mode, out / mode, inputs) for mode in ("inline", "shared")}
        result = dict(study="surface-named-rust-peer-artifacts", issuer=HISTORICAL, candidate=CANDIDATE,
                      machine=platform.machine(), rustc=subprocess.check_output([args.rustc, "--version"], text=True).strip(),
                      original=args.original, modes=rows)
        (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
