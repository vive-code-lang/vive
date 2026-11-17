"""Compare coefficients, both channels' quadrature histories and long-stream clocks with FFmpeg."""
import argparse
import ctypes as C
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
U, I, P, S, D = C.c_uint64, C.c_int, C.c_void_p, C.c_size_t, C.c_double


def libraries(source, stock, link, runtime, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    shared = ["-dynamiclib", "-Wl,-dead_strip", "-Wl,-undefined,dynamic_lookup"] if sys.platform == "darwin" else [
        "-shared", "-Wl,--gc-sections"]
    flags = [cc, "-O3", "-fno-math-errno", "-fPIC"]
    stock_lib, vive_lib = (out / name for name in ("reference.so", "selected.so"))
    subprocess.run([*flags, "-std=c17", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avfilter", "-fno-signed-zeros",
                    "-fvisibility=hidden", "-ffunction-sections", "-fdata-sections", "-I", stock, "-I", source,
                    *shared, HERE / "shift_oracle.c", stock / "libavutil/libavutil.a", "-lm", "-o", stock_lib], check=True)
    subprocess.run([*flags, "-I", runtime, *shared, *(link / (name + ".c") for name in
                    ("shift_coefficients", "shift_f32", "shift_f64")), "-lm", "-o", vive_lib], check=True)
    return C.CDLL(str(stock_lib)), C.CDLL(str(vive_lib))


def ordered(data, width, big):
    if big == (sys.byteorder == "big"):
        return bytes(data)
    return b"".join(data[i:i+width][::-1] for i in range(0, len(data), width))


def equal(actual, expected, context):
    if actual != expected:
        mismatch = next(i for i, (a, b) in enumerate(zip(actual, expected)) if a != b)
        raise ValueError(f"{context}, byte {mismatch}: {actual[mismatch:mismatch+8].hex()} vs "
                         f"{expected[mismatch:mismatch+8].hex()}")


def check(ref, selected):
    taps, channel = ref.oracle_taps, ref.oracle_channel
    taps.argtypes, taps.restype = [I, I, P, P], None
    channel.argtypes, channel.restype = [I] * 5 + [C.c_int64, D, D, P, P, P], None
    generate = selected.vive_shift_coefficients
    generate.argtypes, generate.restype = [P, S] * 2 + [U] * 3, C.c_bool
    rng = random.Random(87311)
    tables = channels = 0
    for rate in (80, 997, 8000, 44100, 48000, 96000, 192000):
        for order in range(1, 17):
            wide, narrow = (C.create_string_buffer(2 * order * w) for w in (8, 4))
            taps(order, rate, wide, narrow)
            for big in (0, 1):
                a, b = C.create_string_buffer(len(wide)), C.create_string_buffer(len(narrow))
                if not generate(a, len(a), b, len(b), order, rate, big):
                    raise ValueError(f"taps refused {rate=} {order=}")
                equal(a.raw, ordered(wide.raw, 8, big), f"double {rate=} {order=}")
                equal(b.raw, ordered(narrow.raw, 4, big), f"float {rate=} {order=}")
                tables += 1
    for wide, kind, width in ((False, "f", 4), (True, "d", 8)):
        process = selected.vive_shift_f64 if wide else selected.vive_shift_f32
        process.argtypes, process.restype = [P, S] * 4 + [U] * 7, C.c_bool
        n = 37
        raw = struct.pack("=" + kind * n, *(rng.uniform(-3, 3) for _ in range(n)))
        for frequency in (0, 1):
            for order, rate in ((1, 8000), (5, 44100), (16, 192000)):
                a, b = C.create_string_buffer(16 * order), C.create_string_buffer(8 * order)
                taps(order, rate, a, b)
                coeff = a.raw if wide else b.raw
                history = struct.pack("=" + kind * (8 * order), *(rng.uniform(-1, 1) for _ in range(8 * order)))
                for pos in (0, (1 << 24) - 11, (1 << 53) - 18, (1 << 62) + 5):
                    shift = -2243.357 if frequency else -.27341
                    level = .8125
                    expected, saved = C.create_string_buffer(len(raw)), C.create_string_buffer(history, len(history))
                    channel(wide, frequency, n, order, rate, pos, shift, level, raw, expected, saved)
                    controls = [struct.unpack("=Q", struct.pack("=d", v))[0] for v in (shift, level)]
                    for big in (0, 1):
                        for copy in (0, 1):
                            inputs = ordered(raw, width, big)
                            src = inputs if copy else b""
                            dst = C.create_string_buffer(bytes(len(raw)) if copy else inputs, len(raw))
                            state = C.create_string_buffer(ordered(history, width, big), len(history))
                            if not process(src, len(src), ordered(coeff, width, big), len(coeff), dst, len(dst),
                                           state, len(state), order, frequency, rate, pos, *controls, big):
                                raise ValueError(f"shift refused {order=} {rate=} {big=}")
                            ctx = f"{kind=} {frequency=} {order=} {rate=} {pos=} {copy=} {big=}"
                            equal(dst.raw, ordered(expected.raw, width, big), "output " + ctx)
                            equal(state.raw, ordered(saved.raw, width, big), "history " + ctx)
                            channels += 1
    print(f"{tables} identical dual-precision coefficient tables and {channels} identical PCM/history pairs")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "stock", "link", "runtime", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    check(*libraries(a.source, a.stock, a.link, a.runtime, a.out.resolve(), a.cc))
