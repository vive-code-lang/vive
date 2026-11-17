"""Check signed mux ordering and stream-copy refusal rules at timestamp boundaries."""
import argparse
import ctypes
from itertools import product
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
NOPTS = -(1 << 63)
MAX = (1 << 63) - 1
MASK = (1 << 64) - 1


def signed(value):
    return ((value + (1 << 63)) & MASK) - (1 << 63)


def ordering(pts, dts, prev, media, timeless, lax, strict):
    guessed = False
    if not timeless:
        if pts != NOPTS and dts != NOPTS and dts > pts:
            pts = dts = sorted((pts, dts, signed(prev + 1)))[1]
            guessed = True
        if media in (0, 1, 3) and dts != NOPTS and prev != NOPTS:
            edge = signed(prev + (not lax))
            if dts < edge:
                if strict:
                    return pts, dts, guessed, dts, 3
                level = 2 if media == 0 or signed(edge - dts) > 2 else 1
                return max(pts, edge) if pts >= dts else pts, edge, guessed, dts, level
    return pts, dts, guessed, 0, 0


def copy(file_start, recording, estimated, cutoff, pts, dts, prior, started, key, initial, audio):
    start = 0 if file_start == NOPTS else file_start
    if recording != MAX and estimated >= signed(recording + start):
        return 2, pts, dts
    if not started:
        if not key and not initial:
            return 1, pts, dts
        if not prior and (estimated < cutoff if pts == NOPTS else pts < signed(cutoff * 2)):
            return 1, pts, dts
        if file_start != NOPTS and estimated < start:
            return 1, pts, dts
    offset = signed(start * 2)
    output_pts = pts if pts == NOPTS else signed(pts - offset)
    if dts == NOPTS:
        dts = signed(estimated * 2)
    elif audio:
        output_pts = signed(dts - offset)
    return 0, output_pts, signed(dts - offset)


def check(native, cc, folder):
    source = HERE / "timestamps.vive"
    roots = ("ffmpeg_copy_packet", "ffmpeg_mux_order")
    subprocess.run([native, "export-many", source, folder, *(x for root in roots for x in (root, "vive_" + root)),
                    "--trust-foreign-module", source], check=True)
    # Use a nonidentity ratio so calls that rescale the wrong timestamp are observable.
    provider = folder / "rescale.c"
    provider.write_text("#include <stdint.h>\n#include <stdbool.h>\nbool ffmts_rescale(uint64_t p, uint64_t v, uint64_t *out) { *out = v * 2; return true; }\n")
    library = folder / "timestamps.so"
    subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-shared", "-I", CORE / "runtime", provider,
                    *(folder / ("vive_" + root + ".c") for root in roots), "-o", library], check=True)
    lib = ctypes.CDLL(str(library))
    word = ctypes.c_uint64
    def fn(name, args, outputs):
        method = getattr(lib, "vive_" + name)
        method.argtypes = [word] * args + [ctypes.POINTER(word)] * outputs
        method.restype = ctypes.c_bool
        def invoke(values):
            result = [word() for _ in range(outputs)]
            assert method(*values, *(ctypes.byref(r) for r in result))
            return tuple(signed(r.value) for r in result)
        return invoke
    order = fn(roots[1], 7, 5)
    values = (NOPTS, NOPTS + 1, -55, -1, 0, 1, 56, MAX - 1, MAX)
    orders = copies = 0
    for args in product(values, values, values, (0, 1, 2, 3, 4), (0, 1), (0, 1), (0, 1)):
        assert order(args) == ordering(*args), args
        orders += 1
    copied = fn(roots[0], 12, 3)
    # Enumerate signed times around both input-start cutoffs, including missing PTS/DTS.
    for start, length, estimated, pts, dts in product((NOPTS, -2, 3), (MAX, 0, 8),
                                                      (-5, 0, 9), (NOPTS, -3, 5), (NOPTS, -4, 7)):
        for toggles in product((0, 1), repeat=5):
            args = (start, length, estimated, 0, pts, dts, *toggles)
            assert copied((0, *args)) == copy(*args), args
            copies += 1
    return orders, copies


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--cc", default="cc")
    options = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        orders, copies = check(options.native_c.resolve(), options.cc, Path(tmp))
    print(f"{orders} signed mux ordering and {copies} stream-copy timestamp outcomes matched")
