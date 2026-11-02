"""Measure the original one-member DefraDB counter operand archive."""
import argparse
import ctypes
import json
from pathlib import Path
import random
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
SOURCE = REPO / "examples/defra/int64_counter.vive"
RECEIPT = REPO / "docs/vive/results/defra-counter-ffi.json"
CLIENT = """#include <stdint.h>
extern int64_t bl_fn_merge_int64_operand(int64_t, int64_t);
int64_t observe_counter(int64_t a, int64_t b) {
    return bl_fn_merge_int64_operand(a, b);
}
"""


def observe(archive, directory, cc):
    wrapper = directory / "observe.c"
    wrapper.write_text(CLIENT)
    shared = directory / "observe.so"
    subprocess.run([cc, "-fPIC", "-shared", wrapper, archive, "-o", shared], check=True)
    merge = ctypes.CDLL(str(shared)).observe_counter
    merge.argtypes = [ctypes.c_int64, ctypes.c_int64]
    merge.restype = ctypes.c_int64
    low, high = -(1 << 63), (1 << 63) - 1
    edges = [low, low + 1, -(1 << 62), -2, -1, 0, 1, 2, 1 << 62, high - 1, high]
    pairs = [(a, b) for a in edges for b in edges]
    rng = random.Random(192001)
    pairs.extend((rng.randint(low, high), rng.randint(low, high)) for _ in range(2048))
    for a, b in pairs:
        expected = ((a + b - low) % (1 << 64)) + low
        if merge(a, b) != expected:
            raise ValueError(f"counter result differs for {a}, {b}")
    return len(pairs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cc", default="clang")
    p.add_argument("--ar", default="ar")
    p.add_argument("--raw-dir", type=Path)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    original = json.loads(RECEIPT.read_text())
    compiler = runpy.run_path(str(REPO / "experiments/compiler.py"))
    program = compiler["compile_source"](SOURCE.read_text())
    with tempfile.TemporaryDirectory(prefix="vive-defra-ffi-") as tmp:
        directory = Path(tmp)
        source = directory / "counter.c"
        source.write_text(compiler["emit"](program, ["merge_int64_operand"]))
        obj = directory / "counter.o"
        archive = directory / "libvive_counter.a"
        flags = original["commands"][0][1:-3]
        subprocess.run([args.cc, *flags, source, "-o", obj], check=True)
        subprocess.run([args.ar, original["commands"][1][1], archive, obj], check=True)
        result = {"source": "examples/defra/int64_counter.vive", "reference": "dab5e9b968",
                  "compiler": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                  "compiler_flags": flags, "emitted_c_bytes": source.stat().st_size,
                  "archive_file_bytes": archive.stat().st_size,
                  "archive_member_bytes": len(subprocess.check_output([args.ar, "p", archive, "counter.o"])),
                  "original_archive_file_bytes": original["archive_file_bytes"],
                  "verified_operand_pairs": observe(archive, directory, args.cc)}
        if args.raw_dir:
            shutil.copytree(directory, args.raw_dir, dirs_exist_ok=True)
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
