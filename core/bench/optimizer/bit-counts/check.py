"""Compare total word counts with a bit-string oracle in Core and native code."""
import argparse
import ctypes as C
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
MASK = (1 << 64) - 1
WORD = C.c_uint64


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    rng = random.Random(20261027)
    words = sorted({0, MASK, *(rng.getrandbits(64) for _ in range(4096)),
                    *((x + d) & MASK for i in range(64) for x in (1 << i, MASK ^ (1 << i))
                      for d in (-1, 0, 1))})
    cases = []
    for x in words:
        bits = f"{x:064b}"
        length = x.bit_length()
        seed = (MASK - x) & MASK
        value, parity = x, 0
        while value:
            value >>= 1
            parity ^= value
        cases.append((x, 64 - length, 64 - len(bits.rstrip("0")), seed,
                      (seed + 3 * length) & MASK, (seed + 3 * (x >> 1).bit_length()) & MASK, parity))
    with tempfile.TemporaryDirectory(prefix="vive-bit-count-") as tmp:
        root = Path(tmp)
        for params, statement, reason in (
            ("x:bytes out?:word", "clz out x", "expected word, found bytes"),
            ("x?:word out?:word", "ctz out x", "not definitely live"),
            ("x:word out?:f64", "clz out x", "expected word, found f64"),
        ):
            bad = root / "bad.vive"
            bad.write_text(f"import storage\nproc invalid in {params} ok = out err =\n  {statement}\n  return ok\nend\n")
            rejected = subprocess.run([args.native_c, "export", bad, "invalid", "vive_invalid"],
                                      capture_output=True, text=True)
            assert rejected.returncode and reason in rejected.stderr
        units = []
        for name in ("count_ends", "count_literals", "shift_frame", "jump_into_loop", "observable_steps"):
            unit = root / (name + ".c")
            unit.write_bytes(subprocess.check_output([args.native_c, "export", HERE / "words.vive",
                                                     name, "vive_" + name]))
            units.append(unit)
        if args.lean:
            casefile = root / "cases"
            casefile.write_text("".join(" ".join(map(str, row)) + "\n" for row in cases))
            env = dict(os.environ, LEAN_PATH=str(CORE / ".lake/build/lib/lean"))
            subprocess.run([args.lean, "--run", HERE / "Reference.lean", HERE / "words.vive",
                            casefile], check=True, env=env, cwd=CORE)
        for mode, flags in (("native", []), ("portable", ["-DVV_PORTABLE_BITCOUNT"])):
            library = root / (mode + ".so")
            subprocess.run([args.cc, "-std=c11", "-O3", "-shared", "-fPIC", "-I", CORE / "runtime",
                            *flags, *units, "-o", library], check=True)
            lib = C.CDLL(str(library))
            fun, literals = lib.vive_count_ends, lib.vive_count_literals
            outputs = [C.POINTER(WORD), C.POINTER(WORD)]
            fun.argtypes, fun.restype = [WORD, *outputs], C.c_bool
            literals.argtypes, literals.restype = outputs, C.c_bool
            hi, lo = WORD(), WORD()
            shift, jump, observed = lib.vive_shift_frame, lib.vive_jump_into_loop, lib.vive_observable_steps
            shift.argtypes, shift.restype = [WORD, WORD, *outputs], C.c_bool
            jump.argtypes, jump.restype = [WORD, WORD, WORD, *outputs], C.c_bool
            observed.argtypes, observed.restype = [WORD, *outputs], C.c_bool
            for x, expected_hi, expected_lo, seed, full, partial, parity in cases:
                assert fun(x, C.byref(hi), C.byref(lo))
                assert (hi.value, lo.value) == (expected_hi, expected_lo), (x, mode)
                assert shift(x, seed, C.byref(hi), C.byref(lo)) and (hi.value, lo.value) == (full, 0)
                for entry, acc in ((0, full), (1, partial)):
                    assert jump(x, seed, entry, C.byref(hi), C.byref(lo)) and (hi.value, lo.value) == (acc, 0)
                assert observed(x, C.byref(hi), C.byref(lo)) and (hi.value, lo.value) == (x.bit_length(), parity)
            assert literals(C.byref(hi), C.byref(lo)) and (hi.value, lo.value) == (64, 63)
            print(args.cc, mode, len(cases), "words matched both counts, four loop paths and the literal pair")


if __name__ == "__main__":
    main()
