"""Compare checked coefficient generation and fourth-order sections with the pinned FFmpeg C."""
import argparse
import ctypes as C
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
U, S, D, I, P = C.c_uint64, C.c_size_t, C.c_double, C.c_int, C.c_void_p


def export(native, out):
    out.mkdir(parents=True, exist_ok=True)
    for name, root, trusted in (("coefficients", "eq_coefficients", ("coefficients", "sections")),
                                ("samples", "eq_band_samples", ("samples",))):
        grants = [arg for module in trusted
                  for arg in ("--trust-foreign-module", HERE / (module + ".vive"))]
        subprocess.run([native, "export-many", HERE / (name + ".vive"), out, root,
                        "vive_" + root, *grants], check=True)


def load(source, stock, generated, runtime, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    shared = ["-dynamiclib", "-Wl,-dead_strip", "-Wl,-undefined,dynamic_lookup"] if sys.platform == "darwin" else [
        "-shared", "-Wl,--gc-sections"]
    flags = [cc, "-fPIC", "-O3", "-fno-math-errno"]
    ref, sel = out / "control.so", out / "selected.so"
    subprocess.run([*flags, "-std=c17", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avfilter", "-fno-signed-zeros",
                    "-fvisibility=hidden", "-ffunction-sections", "-fdata-sections", "-I", stock, "-I", source,
                    *shared, HERE / "section_oracle.c", stock / "libavutil/libavutil.a", "-lm", "-o", ref], check=True)
    subprocess.run([*flags, "-I", runtime, *shared, generated / "vive_eq_coefficients.c",
                    generated / "vive_eq_band_samples.c", "-lm", "-o", sel], check=True)
    return C.CDLL(str(ref)), C.CDLL(str(sel))


def bits(x):
    return struct.unpack("=Q", struct.pack("=d", x))[0]


def ordered(data, big):
    if big == (sys.byteorder == "big"):
        return bytes(data)
    return b"".join(data[i:i+8][::-1] for i in range(0, len(data), 8))


def equal(a, b, label):
    if a != b:
        off = next(i for i in range(0, len(a), 8) if a[i:i+8] != b[i:i+8])
        raise ValueError(f"{label}, word {off // 8}: {a[off:off+8].hex()} vs {b[off:off+8].hex()}")


def check(oracle, selected):
    orig, process = oracle.oracle_equalizer, oracle.oracle_samples
    orig.argtypes, orig.restype = [P, I, D, D, D, I], None
    process.argtypes, process.restype = [P, P, I], None
    design, band = selected.vive_eq_coefficients, selected.vive_eq_band_samples
    design.argtypes, design.restype = [P, S] + [U] * 6, C.c_bool
    band.argtypes, band.restype = [P, S, P, S, U], C.c_bool
    rng = random.Random(78188)
    seed = struct.pack("=36d", *(rng.uniform(-.5, .5) for _ in range(36)))
    data = struct.pack("=113d", *(rng.uniform(-2, 2) for _ in range(113)))
    tables = states = 0
    for kind in range(3):
        for rate in (8000, 44100, 48000, 192000):
            for freq, width in ((0, 800), (rate / 2, rate / 7), (rate * .1571, rate * .0117), (919.75, 0)):
                # Near-zero gains can round to unity inside a section. Compare
                # the resulting finite, infinite and NaN encodings byte for byte.
                for gain in (0, -.125, 2.375, -6, 6, -42.72, 12.5, 1e-20, 1e-15, -1e-15):
                    before = C.create_string_buffer(seed, len(seed))
                    orig(before, kind, freq, width, gain, rate)
                    pcm, after = C.create_string_buffer(data, len(data)), C.create_string_buffer(before.raw, len(seed))
                    process(after, pcm, len(data) // 8)
                    for big in (0, 1):
                        got = C.create_string_buffer(ordered(seed, big), len(seed))
                        ctx = f"{kind=} {rate=} {freq=} {width=} {gain=} {big=}"
                        if not design(got, len(got), kind, bits(freq), bits(width), bits(gain), rate, big):
                            raise ValueError("refused coefficients " + ctx)
                        equal(got.raw, ordered(before.raw, big), "coefficients " + ctx)
                        samples = C.create_string_buffer(ordered(data, big), len(data))
                        if not band(got, len(got), samples, len(samples), big):
                            raise ValueError("refused PCM " + ctx)
                        equal(samples.raw, ordered(pcm.raw, big), "PCM " + ctx)
                        equal(got.raw, ordered(after.raw, big), "history " + ctx)
                        tables += 1
                        states += 1
    print(f"{tables} identical section tables and {states} identical PCM/history pairs")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "stock", "generated", "runtime", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default="clang")
    p.add_argument("--native", type=Path, help="export the checked roots into GENERATED before testing")
    a = p.parse_args()
    if a.native:
        export(a.native.resolve(), a.generated.resolve())
    check(*load(a.source, a.stock, a.generated, a.runtime, a.out.resolve(), a.cc))
