#!/usr/bin/env python3
"""Measure the original FLAC CRC and APNG/MOV/Opus borrowed read windows."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.borrowed_read_windows.products import CORRECTED, HEADERS, programs

MASK = (1 << 64) - 1
QUICK = {"crc": ("vive-table", "vive-corrected", "rust", "clang-cpp"),
         "headers": ("parent", "corrected", "rust", "clang")}
SHIPPING = {"crc": ("before-rust", "after-rust", "before-c", "after-c", "rust", "clang-cpp"),
            "headers": ("before-rust", "after-rust", "rust", "clang")}


def select(args, original):
    cells = original
    if args.edition == "shipping":
        cells = []
        control = "clang-cpp" if args.family == "crc" else "clang"
        for item in original:
            if item["arm"] == control:
                for arm in SHIPPING[args.family]:
                    ref = next((r for r in original if r["arm"] == arm and r["tier"] == item["tier"]
                                and r.get("bits") == item.get("bits") and r.get("name") == item.get("name")
                                and r.get("corpus") == item.get("corpus")), None)
                    cells.append({**item, "arm": arm, "guest_instructions": ref["guest_instructions"] if ref else None})
    if not args.full and not args.regrade:
        roles = QUICK[args.family] if args.edition == "original" else SHIPPING[args.family]
        cells = [r for r in cells if r["tier"] == "x86-64" and r["arm"] in roles]
    operation = args.operation or (None if args.full or args.regrade else
                                   ("crc16" if args.family == "crc" else "mov_stsc"))
    corpus = args.corpus or (None if args.full or args.regrade else "FFmpeg")
    if operation:
        cells = [r for r in cells if r.get("name", f"crc{r.get('bits')}") == operation]
    if args.family == "crc" and corpus:
        cells = [r for r in cells if r["corpus"] == corpus]
    if not cells:
        raise ValueError(f"no original {args.family} input matches this selection")
    return cells


def crc_case(cell, inputs):
    bits = cell["bits"]
    rfc = cell["corpus"] == "RFC9639-D1"
    selected, repeats = (inputs[:1], 256) if rfc else (inputs[1:], 4)
    argv = [str(bits), str(repeats)]
    total, digest = 0, 0
    for frame in selected:
        stop = frame["header_bytes"] if bits == 8 else frame["bytes"] - 2
        value = frame[f"crc{bits}"]
        argv.extend([str(HERE / "crc/inputs" / frame["file"]), str(frame["bytes"]), str(stop), str(value)])
        total += stop * repeats
        for _ in range(repeats):
            digest = (digest * 1099511628211 + value) & MASK
    if total != cell["input_bytes"] or len(selected) * repeats != cell["calls"] or str(digest) != cell["digest"]:
        raise ValueError(f"CRC packet or digest mismatch for {cell['corpus']}/{bits}")
    return argv, str(digest)


def header_case(cell, inputs, output):
    name = cell["name"]
    selected = [r for r in inputs if r["kind"] == name]
    tape = output / (name + ".tape")
    lines = []
    for frame in selected:
        fields = [HERE / "headers/inputs" / frame["file"], frame["bytes"], *frame["args"],
                  *frame["observed"], *([MASK] * (4 - len(frame["observed"])))]
        lines.append(" ".join(map(str, fields)))
    tape.write_text("\n".join(lines) + "\n")
    calls = 1024 * len(selected)
    if calls != cell["calls"]:
        raise ValueError(f"header call count mismatch for {name}")
    return [name, "1024", str(tape)], str(calls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("crc", "headers"))
    parser.add_argument("--edition", choices=("original", "shipping"), default="original")
    parser.add_argument("--full", action="store_true", help="all original input, program and ISA combinations for this edition")
    parser.add_argument("--operation", choices=("crc8", "crc16", *HEADERS))
    parser.add_argument("--corpus", choices=("RFC9639-D1", "FFmpeg"), help="FLAC CRC input set")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--regrade", action="store_true", help="validate the original measured rows without executing programs")
    modes.add_argument("--prepare-only", action="store_true", help="build the selected source products")
    modes.add_argument("--check-only", action="store_true", help="verify all selected real calls without Callgrind")
    parser.add_argument("--expect-original", action="store_true", help="require each available original guest count to match")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.getenv(
        "VIVE_BORROWED_READ_WINDOWS_CACHE", ROOT / ".research-cache/benchmarks/borrowed-read-windows")))
    parser.add_argument("--lake", default=os.getenv("LAKE", "lake"))
    parser.add_argument("--rustc", default=os.getenv("RUSTC"), help="use this rustc instead of the matching Rust 1.99.1 toolchain")
    parser.add_argument("--cc", default=os.getenv("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.getenv("CXX", "clang++-18"))
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--gxx", default="g++-13")
    parser.add_argument("--jobs", type=int, default=1, help="independent marked processes")
    parser.add_argument("--artifacts", type=Path, help="keep raw Callgrind files and header input tapes")
    parser.add_argument("--out", type=Path, help="save the complete JSON report")
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    if args.regrade and args.edition != "original":
        parser.error("the recorded original observations use --edition original")
    original = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))[args.family]
    inputs = json.loads((HERE / args.family / "inputs.json").read_text())
    cells = select(args, original)
    actors = {} if args.regrade else programs(args, cells)
    result = {"family": args.family, "edition": args.edition, "original_fixture_revision": CORRECTED,
              "marker": "profile_region", "selected_cells": len(cells),
              "programs": [{**json.loads((p.parent / "build.json").read_text()), "program_bytes": p.stat().st_size}
                           for p in actors.values()]}
    if not args.prepare_only:
        if args.artifacts:
            args.artifacts.mkdir(parents=True, exist_ok=True)
        context = nullcontext(args.artifacts.resolve()) if args.artifacts else tempfile.TemporaryDirectory()
        with context as directory:
            root = Path(directory)
            def observe(cell):
                arm, tier = cell["arm"], cell["tier"]
                key = cell.get("name") or f"{cell['corpus']}-{cell['bits']}"
                output = root / tier / arm / key
                output.mkdir(parents=True, exist_ok=True)
                argv, expected = (crc_case(cell, inputs) if args.family == "crc" else header_case(cell, inputs, output))
                original_ir = cell["guest_instructions"]
                row = {**cell, "original_guest_instructions": original_ir}
                if args.regrade:
                    if original_ir <= 0:
                        raise ValueError(f"missing original {key} count")
                    return {**row, "source": "retained observation", "expected_stdout": expected}
                command = [actors[(arm, tier)], *argv]
                counter = output / "instructions.callgrind"
                if not args.check_only:
                    command = ["valgrind", "--tool=callgrind", "--collect-atstart=no", "--toggle-collect=profile_region",
                               "--log-file=" + str(output / "valgrind.log"), "--callgrind-out-file=" + str(counter), *command]
                actual = subprocess.check_output(command, text=True).strip()
                if actual != expected:
                    raise ValueError(f"{arm}/{tier}/{key}: expected {expected}, observed {actual}")
                ir = None
                if not args.check_only:
                    ir = next(int(line.split()[1]) for line in counter.read_text().splitlines() if line.startswith("summary:"))
                    if ir <= 0 or (args.expect_original and original_ir is not None and ir != original_ir):
                        raise ValueError(f"{arm}/{tier}/{key}: observed {ir} guest instructions, original {original_ir}")
                return {**row, "source": "source-built program", "stdout": actual, "guest_instructions": ir,
                        "original_count_equal": ir == original_ir if ir is not None and original_ir is not None else None}
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                result["observations"] = list(pool.map(observe, cells))
    rendered = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
