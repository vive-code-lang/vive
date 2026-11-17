"""Compare libavcodec LPC coefficients, shifts and order with the original configured FFmpeg library."""
import argparse
import ctypes as c
import json
from itertools import product
import random
import shlex
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"


def libraries(stock, out, native, cc, emitted):
    src = (stock / "src").resolve()
    out.mkdir(parents=True, exist_ok=True)
    control = out / "liblpc_control.so"
    flags = subprocess.check_output(["make", "-f", "-", "lpc-cflags"], cwd=stock,
        input="include ffbuild/config.mak\nlpc-cflags:\n\t@echo $(CFLAGS)\n", text=True)
    subprocess.run([cc, *shlex.split(flags), "-Wno-missing-prototypes", "-fPIC", "-shared", "-I", stock, "-I", src,
                    HERE / "lpc_oracle.c", stock / "libavcodec/libavcodec.a",
                    stock / "libavutil/libavutil.a", "-lm", "-o", control],
                   check=True)
    unit = emitted or out / "lpc.c"
    if emitted is None:
        with unit.open("wb") as sink:
            subprocess.run([native, "export", HERE / "analysis.vive", "ff_lpc_coefficients",
                            "vive_ff_lpc_coefficients", "--trust-foreign-module", HERE / "lpc_math.vive",
                            "--trust-asm-module", HERE / "lpc_rvv.vive"], stdout=sink, check=True)
    candidate = out / "liblpc_checked.so"
    subprocess.run([cc, "-std=c11", "-O3", "-fno-math-errno", "-fno-signed-zeros", "-fPIC", "-shared", "-I", CORE / "runtime",
                    unit, "-lm", "-o", candidate], check=True)
    ref, got = c.CDLL(str(control)), c.CDLL(str(candidate))
    ref.flac_stock_lpc.argtypes = [c.c_void_p] * 3 + [c.c_int] * 10
    ref.flac_stock_lpc_arithmetic.argtypes = [c.c_uint]
    ref.av_force_cpu_flags.argtypes = [c.c_int]
    got.vive_ff_lpc_coefficients.argtypes = [c.c_void_p, c.c_size_t] * 4 + [c.c_uint64] * 12 + [c.POINTER(c.c_uint64)]
    got.vive_ff_lpc_coefficients.restype = c.c_bool
    return ref, got


def corpus():
    rng = random.Random(1957)
    for n in (17, 32, 65, 128, 511, 1152):
        noise = [rng.randrange(-(1 << 23), 1 << 23) for _ in range(n)]
        walk = state = 0
        smooth = []
        for v in noise:
            walk = (7 * walk + (v >> 12)) // 8
            state = (31 * state + walk) // 32
            smooth.append(state)
        yield "noise", noise
        yield "smooth", smooth
        yield "singular", [(i % 7 - 3) * 32768 for i in range(n)]
        yield "impulse", [int(i == n // 2) * (1 << 30) for i in range(n)]
        yield "silence", [0] * n


def check(stock, out, native, cc, emitted, roundings):
    ref, candidate = libraries(stock, out, native, cc, emitted)
    totals = {}
    failures = {}
    inputs = list(corpus())
    names = {2: "levinson", 3: "cholesky"}
    directions = ("nearest", "down", "up", "zero")
    for direction, cpu in product(roundings, ("auto", "scalar")):
        if ref.flac_test_set_round(directions.index(direction)):
            raise ValueError(("unsupported rounding mode", direction))
        ref.av_force_cpu_flags(-1 if cpu == "auto" else 0)
        modes = set()
        for kind, passes in ((2, 2), (3, 1), (3, 2), (3, 4)):
            count = 0
            flag_differences = {}
            for case, data in inputs:
                n = len(data)
                samples = (c.c_int32 * n)(*data)
                # FLAC/MLP, ALAC and RealAudio have different quantization ranges.
                for lo, hi, precision, max_shift, zero_shift in (
                    (1, 4, 8, 15, 0), (2, 8, 15, 15, 0), (3, min(n - 1, 32), 12, 15, 0),
                    (1, 8, 9, 9, 1), (10, 10, 16, 12, 0),
                ):
                    ref.flac_test_seed_flags()
                    before = ref.flac_test_flags()
                    mode = ref.flac_stock_lpc_arithmetic(hi)
                    if ref.flac_test_flags() != before:
                        raise ValueError(("arithmetic probe changed flags", direction, hi))
                    modes.add(mode)
                    for method in (0, 4):
                        args = (n, lo, hi, precision, kind, passes, method, 0, max_shift, zero_shift)
                        def words(nwords):
                            result = (c.c_int32 * nwords)()
                            c.memset(result, 0x5a, c.sizeof(result))
                            return result
                        expected, actual = words(1024), words(1024)
                        ref_shifts, got_shifts = words(32), words(32)
                        scratch = (c.c_uint8 * (8 * n + 18448))()
                        ref.flac_test_seed_flags()
                        ref_order = ref.flac_stock_lpc(samples, expected, ref_shifts, *args)
                        ref_flags = ref.flac_test_flags()
                        ref.flac_test_seed_flags()
                        order = c.c_uint64()
                        ok = candidate.vive_ff_lpc_coefficients(samples, c.sizeof(samples),
                            actual, c.sizeof(actual), got_shifts, c.sizeof(got_shifts),
                            scratch, len(scratch), *args, sys.byteorder == "big", mode, c.byref(order))
                        got_flags = ref.flac_test_flags()
                        if got_flags & before != before:
                            raise ValueError(("lost caller floating flags", before, got_flags))
                        if got_flags != ref_flags:
                            pair = f"{ref_flags}/{got_flags}"
                            flag_differences[pair] = flag_differences.get(pair, 0) + 1
                        if (not ok or got_flags != ref_flags or ref_order != order.value or
                                bytes(expected) != bytes(actual) or bytes(ref_shifts) != bytes(got_shifts)):
                            mismatches = [(i // 32 + 1, i % 32, a, b) for i, (a, b) in
                                          enumerate(zip(expected, actual)) if a != b]
                            shifts = [(i + 1, a, b) for i, (a, b) in
                                      enumerate(zip(ref_shifts, got_shifts)) if a != b]
                            key = f"{direction}/{cpu}/{names[kind]}/{passes}"
                            result = failures.setdefault(key, {"cases": 0, "first": [
                                case, args, mode, ok, ref_flags, got_flags,
                                ref_order, order.value, mismatches[:3], shifts[:3]]})
                            result["cases"] += 1
                        count += 1
            totals[f"{direction}/{cpu}/{names[kind]}/{passes}"] = {"cases": count, "raised_flag_differences": flag_differences}
        totals[f"{direction}/{cpu}/arithmetic"] = sorted(modes)
    ref.flac_test_set_round(0)
    if failures:
        raise ValueError(json.dumps(failures, indent=2))
    return totals


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True, help="configured and built stock FFmpeg tree")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--cc", default="clang")
    p.add_argument("--roundings", nargs="+", choices=("nearest", "down", "up", "zero"),
                   default=("nearest",))
    p.add_argument("--emitted", type=Path, help="cross-compile the specified previously exported C unit")
    print(json.dumps(check(**vars(p.parse_args())), indent=2))
