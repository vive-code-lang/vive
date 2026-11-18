"""Check polar, S-plane and bilinear polynomial transforms against FFmpeg's original formulas."""
import argparse
import ctypes as C
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
P, I, S, U = C.c_void_p, C.c_int, C.c_size_t, C.c_uint64


def ordered(data, big):
    return b"".join(data[i:i+8][::-1] for i in range(0, len(data), 8)) if big != (sys.byteorder == "big") else data


def check(source, stock, link, runtime, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    shared = ["-dynamiclib", "-Wl,-dead_strip", "-Wl,-undefined,dynamic_lookup"] if sys.platform == "darwin" else [
        "-shared", "-Wl,--gc-sections"]
    flags = [cc, "-std=c17", "-O3", "-fno-math-errno", "-fPIC"]
    native, selected = out / "native.so", out / "checked.so"
    subprocess.run([*flags, "-fno-signed-zeros", "-Wno-pointer-sign", "-ffunction-sections", "-fdata-sections", "-fvisibility=hidden",
                    "-DHAVE_AV_CONFIG_H", "-DBUILDING_avfilter", "-I", stock, "-I", source, *shared,
                    HERE / "coordinates_oracle.c", stock / "libavutil/libavutil.a", "-lm", "-o", native], check=True)
    subprocess.run([*flags, "-I", runtime, *shared, link / "iir_coordinates.c", link / "iir_bilinear.c",
                    "-lm", "-o", selected], check=True)
    orig, got = C.CDLL(str(native)), C.CDLL(str(selected))
    orig.oracle_map.argtypes, orig.oracle_map.restype = [P, I, I], None
    orig.oracle_bilinear.argtypes, orig.oracle_bilinear.restype = [P, I, P], None
    mapped, transformed = got.vive_iir_coordinates, got.vive_iir_bilinear
    mapped.argtypes, mapped.restype = [P, S, U, U], C.c_bool
    transformed.argtypes, transformed.restype = [P, S] * 3 + [U], C.c_bool
    rng = random.Random(15423)
    polar = algebra = 0
    for n in (1, 2, 3, 7, 12, 19, 32):
        coeff = struct.pack("=" + "d"*n, *(rng.uniform(-5, 5) for _ in range(n)))
        expected = C.create_string_buffer(8*n)
        orig.oracle_bilinear(coeff, n, expected)
        for big in (0, 1):
            scratch, dest = C.create_string_buffer(8*n), C.create_string_buffer(8*n)
            if not transformed(ordered(coeff, big), len(coeff), dest, len(dest), scratch, len(scratch), big):
                raise ValueError(f"bilinear transform refused {n} coefficients")
            if dest.raw != ordered(expected.raw, big):
                raise ValueError(f"bilinear polynomial differs at degree {n-1}, big={big}")
            algebra += n
        pairs = struct.pack("=" + "d"*(2*n), *(rng.uniform(-200, 200) for _ in range(2*n)))
        for fmt in (2, 3, 4):
            reference = C.create_string_buffer(pairs, len(pairs))
            orig.oracle_map(reference, n, fmt)
            for big in (0, 1):
                result = C.create_string_buffer(ordered(pairs, big), len(pairs))
                if not mapped(result, len(result), fmt, big) or result.raw != ordered(reference.raw, big):
                    raise ValueError(f"coordinate conversion differs for {fmt=} {n=} {big=}")
                polar += n
    print(f"{algebra} identical polynomial coefficients, {polar} identical mapped complex values")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "stock", "link", "runtime", "out"):
        p.add_argument(arg, type=Path)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    check(a.source, a.stock, a.link, a.runtime, a.out.resolve(), a.cc)
