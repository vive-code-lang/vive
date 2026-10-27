"""Check unsigned integer to binary64 nearest-even conversion without host floats."""
from pathlib import Path
import argparse
import ctypes as C
import os
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MASK = (1 << 64) - 1


def nearest(x):
    if not x:
        return 0
    exponent = x.bit_length() - 1
    if exponent <= 52:
        sig = x << (52 - exponent)
    else:
        quantum = 1 << (exponent - 52)
        sig, rem = divmod(x, quantum)
        if 2 * rem > quantum or (2 * rem == quantum and sig % 2):
            sig += 1
    return ((exponent + 1022) << 52) + sig


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--objects", type=Path, required=True)
    ap.add_argument("--cc", required=True)
    ap.add_argument("--core", type=Path)
    ap.add_argument("--source", type=Path)
    ap.add_argument("--lean", type=Path)
    args = ap.parse_args()
    rng = random.Random(20261027)
    fields = {0, MASK, *(rng.getrandbits(64) for _ in range(8192))}
    for k in range(64):
        fields.update((1 << k) + adj for adj in (-1, 0, 1))
    for k in range(1, 12):
        for significand in ((1 << 52), (1 << 52) + 1, (1 << 53) - 2, (1 << 53) - 1):
            fields.update((significand << k) + (1 << (k - 1)) + adj for adj in (-1, 0, 1))
    fields = sorted(x for x in fields if x <= MASK)
    with tempfile.TemporaryDirectory(prefix="vive-ebml-bits-") as root:
        root = Path(root)
        if args.lean:
            cases = root / "cases"
            cases.write_text("".join(f"{x} {nearest(x)}\n" for x in fields))
            env = dict(os.environ, LEAN_PATH=str(args.core / ".lake/build/lib/lean"))
            subprocess.run([args.lean, "--run", HERE / "Reference.lean", args.source, cases],
                           cwd=args.core, env=env, check=True)
        for arm in ("parent", "candidate", "rust", "cpp"):
            so = root / (arm + ".so")
            subprocess.run([args.cc, "-shared", args.objects / (arm + "-ebml_float_bits.o"),
                            "-o", so], check=True)
            fun = C.CDLL(str(so)).vive_entry
            word = C.c_uint64
            fun.argtypes, fun.restype = [word, C.POINTER(word)], C.c_bool
            for x in fields:
                out = word(MASK)
                assert fun(x, C.byref(out)) and out.value == nearest(x), (arm, x, out.value)
            print(args.cc, arm, len(fields), "exact values at default round-to-nearest")


if __name__ == "__main__":
    main()
