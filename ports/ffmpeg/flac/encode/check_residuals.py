"""Compare FLAC predictors and Rice partitioning with a configured stock FFmpeg build."""
import argparse
import ctypes as C
from pathlib import Path
import random
import shlex
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
WORD, INT, PTR = C.c_uint64, C.c_int32, C.c_void_p


def libraries(build, work, native, cc):
    source = (build / "src").resolve()
    make = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                if "=" in line)
    oracle = work / "oracle.so"
    subprocess.run([cc, "-O2", "-fPIC", "-shared", "-I", build, "-I", source,
                    HERE / "residual_oracle.c", build / "libavcodec/libavcodec.a",
                    build / "libavutil/libavutil.a", *shlex.split(make["EXTRALIBS-avcodec"]),
                    *shlex.split(make["EXTRALIBS-avutil"]), "-o", oracle], check=True)
    roots = ["flac_residual_fixed", "flac_residual_lpc", "flac_rice_plan"]
    for module, names in [("residual", roots[:2]), ("rice", roots[2:])]:
        pairs = [item for name in names for item in (name, "vive_" + name)]
        subprocess.run([native, "export-many", HERE / (module + ".vive"), work, *pairs], check=True)
    candidate = work / "checked.so"
    subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", CORE / "runtime",
                    *(work / ("vive_" + name + ".c") for name in roots), "-o", candidate], check=True)
    ref, impl = C.CDLL(str(oracle)), C.CDLL(str(candidate))
    for name, args in [("flac_residual_fixed", [PTR, WORD] * 2 + [WORD] * 4 + [PTR]),
                       ("flac_residual_lpc", [PTR, WORD] * 3 + [WORD] * 5 + [PTR]),
                       ("flac_rice_plan", [PTR, WORD] * 3 + [WORD] * 7 + [PTR] * 3)]:
        fn = getattr(impl, "vive_" + name)
        fn.argtypes, fn.restype = args, C.c_bool
        setattr(impl, name, fn)
    ref.oracle_fixed.argtypes = [PTR] * 3 + [INT] * 3
    ref.oracle_lpc.argtypes = [PTR] * 4 + [INT] * 4
    ref.oracle_rice.argtypes = [PTR] + [INT] * 6 + [PTR] * 3
    return ref, impl


def packed(values, code, big):
    return struct.pack((">" if big else "<") + str(len(values)) + code, *values)


def predictors(ref, impl):
    cases = refused = 0
    rng = random.Random(9639)
    n = 65
    for bps in [8, 16, 24, 31, 32, 33]:
        half = 1 << (bps - 1)
        inputs = [[i * 3 % 41 - 20 for i in range(n)],
                  [rng.randrange(-half, half) for _ in range(n)],
                  [(-half, half - 1, 0, -1)[i % 4] for i in range(n)]]
        if bps == 33:
            inputs.append([(-2147483648, 2147483648, -2147483649, 0)[i % 4] for i in range(n)])
        for seq in inputs:
            # The upstream DSP reads padding on its unrolled final iteration.
            narrow = (INT * (n + 16))(*seq)
            wide = (C.c_int64 * (n + 16))(*seq)
            source = [packed(seq, "q" if bps == 33 else "i", b) for b in (0, 1)]
            for coefs, order, shift in ([(None, i, 0) for i in range(5)] +
                    [([1] + [0] * (i - 1), i, 0) for i in range(1, 33)] +
                    [([(-1) ** j * (1 + j % 5) for j in range(i)], i, s)
                     for i, s in [(1, 0), (4, 1), (17, 3), (32, 15)]]):
                expected = (INT * (n + 16))()
                if coefs is None:
                    valid = ref.oracle_fixed(narrow, wide, expected, n, order, bps)
                else:
                    native_coefs = (INT * 32)(*coefs)
                    valid = ref.oracle_lpc(narrow, wide, expected, native_coefs, n, order, bps, shift)
                for big, data in enumerate(source):
                    out, status = C.create_string_buffer(n * 4), WORD(99)
                    if coefs is None:
                        ok = impl.flac_residual_fixed(data, len(data), out, n * 4, n, order,
                                                      bps, big, C.byref(status))
                    else:
                        coeff = packed(coefs, "i", big)
                        ok = impl.flac_residual_lpc(data, len(data), coeff, len(coeff), out, n * 4,
                                                    n, order, shift, bps, big, C.byref(status))
                    key = (bps, coefs, order, shift, big, seq[:6])
                    assert ok and status.value == valid, (key, "valid", ok, status.value, valid)
                    if valid:
                        got = struct.unpack((">" if big else "<") + f"{n}i", out.raw)
                        for j, (a, b) in enumerate(zip(got, expected)):
                            assert a == b, (key, "sample", j, a, b)
                    refused += not valid
                    cases += 1
    return cases, refused


def partitions(ref, impl):
    cases = 0
    rng = random.Random(9811)
    vectors = [(8, 0, [0] * 4 + [2] * 4, 0, 1),
               (2048, 4, [rng.randrange(-0x7fffffff, 0x80000000) if (i // 8) % 2 else 0
                          for i in range(2048)], 0, 8),
               (65535, 32, [-0x80000000, 0x7fffffff, -1] * 21845, 8, 8)]
    for n in (31, 32, 96, 256, 511, 1024):
        for order in (0, 4, min(n - 1, 32)):
            vectors.extend((n, order, samples, low, high) for samples in
                           ([0] * n, [rng.randrange(-50, 51) for _ in range(n)],
                            [rng.randrange(-32767, 32768) if i % 64 < 18 else 0 for i in range(n)])
                           for low, high in [(0, 8), (3, 5), (8, 8)])
    for n, order, seq, low, high in vectors:
        for exact in (0, 1):
            for mode in (4, 5):
                params, estimated, encoded = (INT * 256)(), WORD(), WORD()
                p = ref.oracle_rice((INT * n)(*seq), n, order, mode, low, high, exact,
                                    params, C.byref(estimated), C.byref(encoded))
                # The two partitions tie with one partition on this vector.
                if n == 8 and exact:
                    assert (p, estimated.value) == (1, 28)
                for big in (0, 1):
                    raw = packed(seq, "i", big)
                    got = C.create_string_buffer(1024)
                    scratch = C.create_string_buffer(32 * 256 * 8)
                    selected, cost, bits = WORD(99), WORD(), WORD()
                    ok = impl.flac_rice_plan(raw, len(raw), got, len(got), scratch, len(scratch),
                                            n, order, mode, low, high, exact, big,
                                            C.byref(selected), C.byref(cost), C.byref(bits))
                    key = (n, order, low, high, exact, mode, big, seq[:8])
                    assert ok and (selected.value, cost.value, bits.value) == (p, estimated.value, encoded.value), (
                        key, (selected.value, cost.value, bits.value), (p, estimated.value, encoded.value))
                    assert got.raw[:4 << p] == packed(params[:1 << p], "i", big), (key, "parameters")
                    cases += 1
    return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured, built FFmpeg stock directory")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        ref, impl = libraries(args.stock.resolve(), Path(tmp), args.native.resolve(), args.cc)
        n, refused = predictors(ref, impl)
        print(f"{n} predictor comparisons ({refused} rejected), {partitions(ref, impl)} Rice comparisons")
