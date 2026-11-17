"""Compare the authored port, unedited lift and pinned DTS implementation."""
import argparse
import ctypes
from itertools import chain, product
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from dca.fixed.build import ENTRIES, HERE, ROOTS
from authoring.lift.scalar import lift
from native_exports import export_sources


def arguments(name):
    if name == "norm__":
        return ("int64_t", "int")
    if name == "mul__":
        return ("int32_t", "int32_t", "int")
    if name.startswith("mul"):
        return ("int32_t", "int32_t")
    return ("int32_t" if name == "clip23" else "int64_t",)


def shared(out, name, cc, sources, flags):
    so = out / (name + ".so")
    subprocess.run([cc, "-std=c11", "-fPIC", "-O2", "-shared", *flags, *sources, "-o", so], check=True)
    return ctypes.CDLL(str(so))


def scalar_modules(out, src, config, core, cc):
    include = ["-I" + str(src), "-I" + str(config)]
    wrappers = ['#include "libavcodec/dcamath.h"']
    for name in ENTRIES:
        params = arguments(name)
        decl = ", ".join(f"{ty} arg{i}" for i, ty in enumerate(params))
        use = ", ".join(f"arg{i}" for i in range(len(params)))
        wrappers.append(f"int32_t stock_{name}({decl}) {{ return {name}({use}); }}")
    reference = out / "reference.c"
    reference.write_text("\n".join(wrappers))
    stock = shared(out, "stock", cc, [reference], include)
    lifted = out / "lifted.vive"
    lifted.write_text(lift(src / "libavcodec/dcamath.h", ENTRIES.items(), "dca_", cc, include))
    checked = []
    for module in (HERE / "math.vive", lifted):
        units = export_sources(core / ".lake/build/bin/nativeC", out / module.stem, [(module, ROOTS)])
        checked.append(shared(out, module.stem, cc, units, ["-I" + str(core / "runtime")]))
    return stock, checked


def samples(name, rng):
    lo, hi = -(1 << 31), (1 << 31) - 1
    signed = [lo, lo + 1, -(1 << 23) - 1, -(1 << 23), -1, 0, 1, (1 << 23) - 1, 1 << 23, hi - 1, hi]
    if name == "clip23":
        yield from ((a,) for a in signed + [rng.randint(lo, hi) for _ in range(1000)])
        return
    dynamic = name.endswith("__")
    shifts = [-2, 0, 1, 7, 13, 16, 20, 21, 23, 31, 32, 62, 63] if dynamic else [
        int(name.removeprefix("mul").removeprefix("norm"))]
    for bits in shifts:
        bias = (1 << (bits - 1)) if bits > 0 else 0
        extra = (bits,) if dynamic else ()
        if name.startswith("mul"):
            pairs = ((rng.randint(lo, hi), rng.randint(lo, hi)) for _ in range(300))
            for a, b in chain(product(signed, repeat=2), pairs):
                if a * b + bias < 1 << 63:
                    yield (a, b, *extra)
        else:
            low, high = -(1 << 63), (1 << 63) - 1 - bias
            values = [low, high, *signed, *(rng.randint(low, high) for _ in range(300))]
            if bits > 0:
                values += [(whole << bits) + bias + offset for whole in (-2, -1, 0, 1)
                           for offset in (-1, 0, 1)]
            yield from ((a, *extra) for a in values if low <= a <= high)


def compare_scalars(out, args):
    stock, checked = scalar_modules(out, args.source, args.config, args.core, args.cc)
    rng, total = random.Random(0xDCA), 0
    word = ctypes.c_uint64
    for c_name, surface in ENTRIES.items():
        functions = [getattr(lib, "vive_dca_" + surface) for lib in checked]
        original = getattr(stock, "stock_" + c_name)
        original.argtypes = [ctypes.c_int64 if t == "int64_t" else ctypes.c_int32 for t in arguments(c_name)]
        original.restype = ctypes.c_int32
        for f in functions:
            f.argtypes = [word] * len(original.argtypes) + [ctypes.POINTER(word)]
            f.restype = ctypes.c_bool
        for values in samples(c_name, rng):
            expected = original(*values)
            for f in functions:
                result = word()
                if not f(*values, ctypes.byref(result)) or result.value != word(expected).value:
                    raise ValueError(f"{surface}{values}: {expected} vs {result.value:#x} in {f.__name__}")
            total += 1
    print(f"{len(ENTRIES)} DTS functions, {total} input tuples matched original C in both Surface modules")


def check_history(out, args):
    units = export_sources(args.core / ".lake/build/bin/nativeC", out / "encoder",
                           [(HERE / "history.vive", ["dca_history"])])
    update = shared(out, "history", args.cc, units, ["-I" + str(args.core / "runtime")]).vive_dca_history
    update.argtypes = [ctypes.c_void_p, ctypes.c_size_t] * 3 + [ctypes.c_uint64] * 3
    update.restype = ctypes.c_bool
    # 5.1 encoder history uses FC, FL, FR, SL, SR, LFE order.
    order = (ctypes.c_uint8 * 5)(2, 0, 1, 4, 5)
    samples = (ctypes.c_uint32 * (6 * 512))(*range(6 * 512))
    history = type(samples)()
    if not update(history, ctypes.sizeof(history), samples, ctypes.sizeof(samples), order,
                  len(order), 6, len(order), 3):
        raise ValueError("valid 5.1 history refused")
    expected = [i * 6 + lane for lane in [*order, 3] for i in range(512)]
    if list(history) != expected:
        raise ValueError("history did not preserve each channel's previous frame")
    print("checked all 3072 samples in the six encoder history rows")


def compare_cli(stock, vive, lfe_control=None):
    rng = random.Random(48000)

    def run(program, data, *args):
        return subprocess.run([program, "-v", "error", *args, "pipe:1"], input=data,
                              stdout=subprocess.PIPE, check=True).stdout

    for channels in ((1, 2, 6) if lfe_control else (1, 2)):
        # Silence, full-scale impulses, and independent noise exercise adaptive
        # prediction, changing scale factors, channel layout and quantization.
        pcm = b"".join(struct.pack("<h", (0 if i < 512 else (-32768, 32767)[ch & 1]
                                          if i % 127 == 0 else rng.randint(-32768, 32767)))
                       for i in range(4609) for ch in range(channels))
        for predictor in (0, 1):
            encode = ("-f", "s16le", "-ar", "48000", "-ac", str(channels), "-i", "pipe:0",
                      "-c:a", "dca", "-strict", "-2", "-b:a", "1411200",
                      "-dca_adpcm", str(predictor), "-f", "dts")
            packet = run(lfe_control if channels == 6 else stock, pcm, *encode)
            if not packet or run(vive, pcm, *encode) != packet:
                raise ValueError(f"{channels} channels, ADPCM={predictor}: DTS packet mismatch")
            for flags in ((), ("-flags", "+bitexact")):
                decode = (*flags, "-f", "dts", "-i", "pipe:0", "-c:a", "pcm_s32le", "-f", "s32le")
                samples = run(stock, packet, *decode)
                if len(samples) < len(pcm) * 2 or run(vive, packet, *decode) != samples:
                    raise ValueError(f"{channels} channels, ADPCM={predictor} {flags}: PCM mismatch")
            print(f"{channels} channels, ADPCM={predictor}: {len(packet)} DTS bytes, "
                  f"{len(samples)} PCM bytes per decoder mode")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True, type=Path, help="unmodified pinned FFmpeg source root")
    parser.add_argument("--config", required=True, type=Path, help="configured stock build directory")
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--ffmpeg", type=Path, nargs=2, metavar=("STOCK", "VIVE"))
    parser.add_argument("--lfe-control", type=Path, help="C encoder built with native-lfe-history.patch")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        compare_scalars(Path(temp), args)
        check_history(Path(temp), args)
    if args.ffmpeg:
        compare_cli(*args.ffmpeg, args.lfe_control)
