"""Compare public channel layout matrices and planar mixing against stock FFmpeg."""
import argparse
from ctypes import CDLL, POINTER, byref, cast, c_char_p, c_double, c_int, c_uint, c_void_p, create_string_buffer
from itertools import product
from io import BytesIO
from pathlib import Path
import random
import shlex
import struct
import subprocess
import sys
import tempfile
import wave


class Probe:
    def __init__(self, library):
        self.lib = CDLL(str(library))
        self.lib.probe_matrix.argtypes = [c_char_p, c_char_p, c_int, *[c_double] * 5,
                                          POINTER(c_double), c_int]
        self.lib.probe_samples.argtypes = [c_char_p, c_char_p, c_int, POINTER(c_double),
                                           c_void_p, c_void_p, c_int, c_int]
        self.lib.probe_rounding.argtypes = [c_int]
        self.lib.probe_init_limit.argtypes = [c_int, c_uint, POINTER(c_int)]

    def matrix(self, from_, to, encoding, maximum, volume, stride, gains=(.723, .351, .193)):
        count = abs(stride)*63 + 64
        matrix = (c_double * count)(*([0.3125] * count))
        first = cast(byref(matrix, max(0, -stride)*63*8), POINTER(c_double))
        rc = self.lib.probe_matrix(from_.encode(), to.encode(), encoding, *gains,
                                   maximum, volume, first, stride)
        return rc, bytes(matrix)

    def samples(self, from_, to, mode, matrix, input_, frames, alias=0):
        data = create_string_buffer(input_)
        out = create_string_buffer(bytes([0x93]) * (3*frames*8 + 16))
        coeff = (c_double * len(matrix))(*matrix) if matrix else None
        rc = self.lib.probe_samples(from_.encode(), to.encode(), mode, coeff, data, out, frames, alias)
        return rc, out.raw

    def init_limit(self, mode, limit):
        retry = c_int()
        return self.lib.probe_init_limit(mode, limit, byref(retry)), retry.value


def check(stock, checked):
    matrices = refused = mixes = 0
    layouts = ("mono", "stereo", "2.1", "3.0", "4.0", "5.1", "5.1(side)", "6.1",
               "7.1", "7.1(wide)", "22.2", "downmix", "FL+FR+TFL+TFR",
               "FL+FR+TFC", "FR+FL+FC", "FL+FC", "LFE", "BL")
    for source, dest in product(layouts, repeat=2):
        for enc, limit, volume, stride in ((0, 1., 1., 64), (1, 12., 0., 69),
                                           (2, .77, -.67, 64), (2, 1., .71, 47)):
            args = source, dest, enc, limit, volume, stride
            a, b = stock.matrix(*args), checked.matrix(*args)
            if a != b:
                pos = next((i//8 for i, (x, y) in enumerate(zip(a[1], b[1])) if x != y), None)
                raise AssertionError(("matrix", args, a[0], b[0], pos))
            if a[0] < 0:
                refused += 1
            else:
                matrices += 1
    r = random.Random(411)
    for src, channels in (("stereo", 2), ("5.1", 6), ("7.1", 8)):
        random_rows = [r.uniform(-.49, .49) for _ in range(2*channels)]
        unity = [float(i == 0) for i in range(channels)] + [0.] * channels
        two = [(-.45 if i == 0 else .8 if i == 1 else 0.) for i in range(channels)] * 2
        amplified = [1.81251, -.23457, *([0.] * (channels - 2))] * 2
        one = [1.60617, *([0.] * (channels - 1))] * 2
        for mode, fmt in enumerate(("h", "i", "f", "d")):
            for frames in (1, 16, 63, 64, 65, 129):
                if mode < 2:
                    bits = 16 if mode == 0 else 32
                    values = [r.randrange(-(1 << (bits-1)), 1 << (bits-1))
                              for _ in range(channels*frames)]
                else:
                    values = [r.uniform(-1., 1.) for _ in range(channels*frames)]
                inp = struct.pack(f"={len(values)}{fmt}", *values)
                for label, weights in (("auto", None), ("general", random_rows),
                                       ("unity/silent", unity), ("pair", two),
                                       ("clipped pair", amplified), ("clipped single", one)):
                    args = src, "stereo", mode, weights, inp, frames
                    a, b = stock.samples(*args), checked.samples(*args)
                    if a != b or a[0] != frames:
                        pos = next((n for n, pair in enumerate(zip(a[1], b[1])) if pair[0] != pair[1]), None)
                        raise AssertionError(("mix", src, label, mode, frames, a[0], b[0], pos))
                    mixes += 1
                if channels >= 6 and frames == 65:
                    for alias in (1, 2, 3):
                        args = src, "stereo", mode, None, inp, frames, alias
                        a, b = stock.samples(*args), checked.samples(*args)
                        if a != b:
                            raise AssertionError(("overlapping planes", src, mode, alias))
                        mixes += 1
                if channels == 2 and frames == 65:
                    args = src, "stereo", mode, amplified, inp, frames, 4
                    if stock.samples(*args) != checked.samples(*args):
                        raise AssertionError(("shifted weighted pair", mode))
                    mixes += 1
                if channels == 2 and mode < 2 and frames == 16:
                    for weights in ([2.0**55, -.25, .75, -2.0**55],
                                    [float("inf"), .5, float("nan"), 1.]):
                        args = src, "stereo", mode, weights, inp, frames
                        if stock.samples(*args) != checked.samples(*args):
                            raise AssertionError(("out-of-range matrix quantization", mode, weights))
                        mixes += 1
    print(f"Matched {matrices} public channel matrices, {refused} layout refusals, "
          f"and {mixes} planar packet conversions")
    for stride in (-72, 0, 3):
        args = "7.1", "stereo", 2, .85, .77, stride
        if stock.matrix(*args) != checked.matrix(*args):
            raise AssertionError(("overlapping or negative row stride", stride))
    rounding_cases = 0
    refused_allocations = 0
    for mode in range(4):
        for limit in (64, 200, 255, 256, 257, 511, 512, 513, 1024, 8192):
            a, b = stock.init_limit(mode, limit), checked.init_limit(mode, limit)
            if a != b or a[1] != 0:
                raise AssertionError(("allocation/retry", mode, limit, a, b))
            refused_allocations += a[0] < 0
    print(f"Matched 40 allocation-limit and retry cases, including {refused_allocations} refusals")
    frames = 67
    for rounding in range(4):
        if stock.lib.probe_rounding(rounding):
            raise RuntimeError("platform rounding mode unavailable")
        try:
            args = "7.1", "stereo", 2, .85, .77, 64
            if stock.matrix(*args) != checked.matrix(*args):
                raise AssertionError(("rounding matrix", rounding))
            rounding_cases += 1
            exceptional = ((-0., 0., 0., 1., 1.), (float("inf"), -.81, -float("inf"), float("inf"), 0.),
                           (float("nan"), .1, -0., 1., .77), (.25, -.51, .125, 0., 1.),
                           (5e-324, -5e-324, 5e-324, 1., 1.))
            for center, surround, lfe, limit, volume in exceptional:
                args = "7.1", "stereo", 2, limit, volume, 64, (center, surround, lfe)
                if stock.matrix(*args) != checked.matrix(*args):
                    raise AssertionError(("signed zero, nonfinite or subnormal gains", rounding, args))
                rounding_cases += 1
            for mode, fmt in enumerate(("h", "i", "f", "d")):
                values = [r.randrange(-31000, 31001) for _ in range(2*frames)]
                if mode >= 2:
                    values = [value/31000 for value in values]
                inp = struct.pack(f"={len(values)}{fmt}", *values)
                args = "stereo", "stereo", mode, [.47, -.309, -.271, .614], inp, frames
                a, b = stock.samples(*args), checked.samples(*args)
                if a != b or a[0] != frames:
                    raise AssertionError(("rounding mix", rounding, mode, a[0], b[0]))
                rounding_cases += 1
        finally:
            stock.lib.probe_rounding(0)
    print(f"Matched {rounding_cases} additional matrix and mix calls in four rounding modes")


def link(build, mode, out, cc):
    target = build / mode
    config = dict(line.split("=", 1) for line in (target / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    libs = [flag for key in ("EXTRALIBS-swresample", "EXTRALIBS-avutil")
            for flag in shlex.split(config.get(key, ""))]
    source = build / ("src-stock" if mode == "stock" else "src-vive")
    library = out / (mode + (".dylib" if sys.platform == "darwin" else ".so"))
    search = ["-L" + str(path) for path in (build / ("link-" + mode), build / "link") if path.is_dir()]
    subprocess.run([cc, "-O2", "-fPIC", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    "-I", target, "-I", source, Path(__file__).with_name("probe.c"),
                    target / "libswresample/libswresample.a", target / "libavutil/libavutil.a",
                    *search,
                    *libs, "-o", library], check=True)
    return Probe(library)


def check_cli(build):
    rng = random.Random(926)
    data = BytesIO()
    with wave.open(data, "wb") as stream:
        stream.setparams((8, 2, 44100, 0, "NONE", "not compressed"))
        stream.writeframes(struct.pack("=4096h", *(rng.randrange(-32768, 32768) for _ in range(4096))))
    for fmt in ("s16p", "s32p", "fltp", "dblp"):
        output = []
        for mode in ("stock", "vive"):
            result = subprocess.run([build / mode / "ffmpeg", "-loglevel", "error", "-channel_layout",
                                     "7.1", "-i", "pipe:0", "-af", f"aresample=44100:tsf={fmt}",
                                     "-ac", "2", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"],
                                    input=data.getvalue(), stdout=subprocess.PIPE, check=True)
            output.append(result.stdout)
        if output[0] != output[1] or len(output[0]) != 512*2*2:
            raise AssertionError(("ffmpeg 7.1 to stereo", fmt, *(len(o) for o in output)))
    print("Matched four registered ffmpeg 7.1-to-stereo pipe transcodes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="directory containing matched stock and vive FFmpeg builds")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("libraries", type=Path, nargs="*", metavar="PROBE")
    args = parser.parse_args()
    if args.build:
        with tempfile.TemporaryDirectory() as out:
            check(*(link(args.build.resolve(), mode, Path(out), args.cc) for mode in ("stock", "vive")))
        check_cli(args.build.resolve())
    else:
        if len(args.libraries) != 2:
            parser.error("supply --build DIRECTORY or a pair of linked probes")
        check(*(Probe(path.resolve()) for path in args.libraries))
