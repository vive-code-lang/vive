"""Measure the original optimized fixed-volume provider ELF symbols and instruction counts."""
import argparse
from collections import Counter
import ctypes
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from packet_emission import E216, REPO, issuer

DATA = HERE / "sources/volume"


def check_samples(lib, symbol):
    word = ctypes.c_uint64
    plane_type = ctypes.c_uint8 * 16
    count = word()
    f = getattr(lib, symbol)
    args = [ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t, word]
    if symbol.endswith("_s32"):
        f.argtypes = [*args, word, ctypes.POINTER(word)]
        fmt, samples, gain = "<4i", [1024, -2048, 8192, -16384], [128, 0]
    else:
        f.argtypes = [*args, ctypes.POINTER(word)]
        fmt, samples, gain = "<4f", [1.0, -2.0, 4.0, -8.0], [0x3f000000]
    f.restype = ctypes.c_bool
    plane = plane_type.from_buffer_copy(struct.pack(fmt, *samples))
    if not f(plane, len(plane), *gain, ctypes.byref(count)) or struct.unpack(fmt, bytes(plane)) != tuple(v / 2 for v in samples):
        raise ValueError(f"{symbol} produced incorrect half-volume samples")
    if f(plane, len(plane) - 1, *gain, ctypes.byref(count)):
        raise ValueError(f"{symbol} accepted a partial sample")
    return {"checked_samples": len(samples), "partial_sample_refused": True}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_AUTHORING_CACHE", "/tmp/vive-authoring-history")))
    p.add_argument("--e216-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="gcc-13")
    p.add_argument("--raw-dir", type=Path)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    original = json.loads((DATA / "original.json").read_text())
    core = issuer(args, E216)
    source_sizing, rows = {}, []
    with tempfile.TemporaryDirectory(prefix="vive-volume-symbols-") as tmp:
        for record in original["objects"]:
            arm, symbol = record["arm"], record["function"]
            source = DATA / (arm + ".vive")
            body = source.read_bytes()
            lines = body.decode().splitlines()
            source_sizing[arm] = {"bytes": len(body), "physical_lines": len(lines),
                                  "nonblank_noncomment_lines": sum(bool(s.strip()) and not s.lstrip().startswith("#") for s in lines)}
            folder = Path(tmp) / arm
            folder.mkdir(exist_ok=True)
            name = symbol.removeprefix("vive_")
            unit, obj = folder / (name + ".c"), folder / (name + ".o")
            with unit.open("wb") as output:
                subprocess.run([core / ".lake/build/bin/nativeC", "export", source, name, symbol],
                               env={**os.environ, "VIVE_STDLIB": str(core / "std")}, stdout=output, check=True)
            subprocess.run([args.cc, *original["flags"], "-I", core / "runtime", "-c", unit, "-o", obj], check=True)
            listing = subprocess.check_output(["nm", "-S", "--defined-only", obj], text=True)
            extent = next(int(parts[1], 16) for line in listing.splitlines()
                          if len(parts := line.split()) == 4 and parts[-1] == symbol)
            asm = subprocess.check_output(["objdump", "-d", "-M", "intel", "--no-show-raw-insn",
                                          "--disassemble=" + symbol, obj], text=True)
            (folder / (name + ".s")).write_text(asm)
            instructions = Counter(re.findall(r"^\s*[0-9a-f]+:\s+([a-z][a-z0-9]*)", asm, re.M))
            counts = {key: instructions[key] for key in record["full_symbol_opcode_counts"]}
            shifts = {op: n for op, n in instructions.items() if op.startswith(("psra", "psrl"))}
            library = folder / (name + ".so")
            subprocess.run([args.cc, "-shared", obj, "-o", library], check=True)
            rows.append({"arm": arm, "function": symbol, "symbol_bytes": extent, "full_symbol_opcode_counts": counts,
                         "suffixed_shift_mnemonics": shifts, "checks": check_samples(ctypes.CDLL(str(library)), symbol)})
        if args.raw_dir:
            shutil.copytree(tmp, args.raw_dir, dirs_exist_ok=True)
    result = {"issuer": E216, "sources": original["sources"], "source_sizing": source_sizing,
              "original_source_sizing": original["source_sizing"], "objects": rows, "original_objects": original["objects"]}
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
