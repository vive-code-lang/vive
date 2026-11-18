"""Compare FFmpeg's actual normalized filter coefficients, positions and cascade plans."""
import argparse
from contextlib import ExitStack
from pathlib import Path
import shlex
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
KERNELS = ((1, 123456, 123456), (2, 123456, 123456), (4, 123456, 123456),
           (4, 0, 0.5), (4, 0.3333333333, 0.3333333333), (8, 123456, 0),
           (8, 1.5, 0), (16, 0, 0), (32, 0, 0), (64, 0, 0.6),
           (128, 123456, 0), (128, 2.75, 0), (256, 0, 0),
           (512, 123456, 0), (512, 2.5, 0), (1024, 0, 0))


def stock_layout(stock, cc, directory):
    source = (stock / "src/libswscale/utils.c").read_text()
    first = source.index("int ff_shuffle_filter_coefficients(")
    last = source.index("\n}\n", first) + 3
    function = source[first:last].replace("ff_shuffle_filter_coefficients", "probe_stock_filter_layout", 1)
    unit, obj = directory / "stock_layout.c", directory / "stock_layout.o"
    unit.write_text('#include "config.h"\n#include "libavutil/x86/cpu.h"\n'
                    '#include "libavutil/mem.h"\n#include "libswscale/swscale_internal.h"\n' + function)
    subprocess.run([cc, "-std=c11", "-O2", "-I", stock, "-I", (stock / "src").resolve(),
                    "-c", unit, "-o", obj], check=True)
    return obj


def build_probe(build, cc, link, exe, stock=None):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    cmd = [cc, "-std=c11", "-O2", "-I", build, "-I", (build / "src").resolve(), HERE / "probe.c",
           build / "libswscale/libswscale.a", build / "libavutil/libavutil.a"]
    if link:
        features = (build / "config.h").read_text().splitlines()
        if "#define ARCH_X86_64 1" in features and "#define CONFIG_LIBVIVE_SWSCALE 1" in features:
            # The candidate's actual coefficient-preparation entry now always gives
            # its checked row readers their canonical layout, even for direct callers.
            cmd.insert(cmd.index(HERE / "probe.c") + 1, stock_layout(stock, cc, exe.parent))
        cmd.extend(("-L", link))
    for name in ("swscale", "avutil"):
        cmd += shlex.split(config["EXTRALIBS-" + name])
    subprocess.run([*cmd, "-o", exe], check=True)


def cases():
    for mode, a, b in KERNELS:
        for dim in ((1, 3, 9, 2), (7, 15, 3, 6), (9, 6, 19, 12),
                    (17, 19, 17, 21), (157, 43, 12, 29)):
            for src, dst in (("gray", "gray"), ("yuv420p", "yuv422p"),
                             ("rgb24", "yuv420p10le")):
                for vector, phase, flags in ((0, 0, 0), (0, 192, 1 << 19),
                                             (1, 0, 0), (2, 64, 0), (3, 0, 0), (4, 128, 0)):
                    yield src, dst, *dim, mode | flags, a, b, vector, phase
    # Cascade and parameter refusal use the same public call.
    for mode, a in ((512, 3.0), (512, 26.0), (1024, 0.0)):
        yield "yuv420p", "yuv420p", 897, 37, 9, 25, mode, a, 123456, 0, 192
    # Negative public chroma origins distinguish explicit offsets from the
    # automatic -513 and -1 sentinels. Resampling exposes the full table.
    for phase in (-513, -512, -1, 511, 512):
        yield "yuv420p", "yuv444p", 17, 11, 29, 7, 4, 0, 0.6, 0, phase
    for support in (25.0, 25.5):
        yield "gray", "gray", 43, 17, 19, 9, 512, support, 0, 0, 0
    # Only one vertical channel exceeds the worker's tap limit. The
    # surviving luma or chroma table is observable on the parent context.
    for sf, df, height in (("yuv420p","yuv444p",5), ("yuv444p","yuv420p",17)):
        yield sf, df, 17, 449, 13, height, 512, 123456, 123456, 0, 0


def word(pipe):
    raw = pipe.read(4)
    if len(raw) != 4:
        raise EOFError("probe closed before returning a full table")
    return struct.unpack("=i", raw)[0]


def compare(stock, vive, count):
    def number():
        left, right = word(stock), word(vive)
        if left != right:
            raise ValueError(f"stock {left}, Vive {right}")
        return left

    def context():
        if not number():
            return
        for label in ("horizontal luma", "horizontal chroma", "vertical luma", "vertical chroma"):
            n, taps = number(), number()
            if not n:
                continue
            count[0] += 1
            for kind, length in (("positions", n * 4), ("weights", n * taps * 2)):
                left, right = stock.read(length), vive.read(length)
                if len(left) != length or len(right) != length:
                    raise EOFError("probe stopped within a filter row")
                if left != right:
                    offset = next(i for i, (l, r) in enumerate(zip(left, right)) if l != r)
                    raise ValueError(f"{label} {kind} byte {offset}, stock {left[offset]}, Vive {right[offset]}")
                count[1] += length
        for _ in range(3):
            context()

    if number() >= 0:
        context()


def run(exes):
    checked = 0
    count = [0, 0]
    for cpu in ("0", "1"):
        with ExitStack() as stack:
            children = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                        for exe in exes]
            try:
                for case in cases():
                    for child in children:
                        child.stdin.write((" ".join(map(str, case)) + "\n").encode())
                        child.stdin.flush()
                    try:
                        compare(children[0].stdout, children[1].stdout, count)
                    except (ValueError, EOFError) as e:
                        raise RuntimeError(f"CPU dispatch {cpu}, {case}: {e}") from e
                    checked += 1
            finally:
                for child in children:
                    child.stdin.close()
                    child.stdout.close()
            for child in children:
                if child.wait():
                    raise RuntimeError(f"{child.args} exited {child.returncode}")
    print(f"{checked} public context initializations, {count[0]} tables, "
          f"{count[1]} bytes of coefficients and positions, scalar and native CPU dispatch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exes = [Path(tmp) / name for name in ("stock", "vive")]
        build_probe(opts.stock.resolve(), opts.cc, None, exes[0])
        build_probe(opts.vive.resolve(), opts.cc, opts.link.resolve(), exes[1], opts.stock.resolve())
        run(exes)
