"""Compare complete output planes of separately linked FFmpeg 8.1.1 libraries."""
import argparse
from contextlib import ExitStack
import itertools
import json
from pathlib import Path
import shlex
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(build, target, cc, link, source=HERE / "probe.c"):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    command = [cc, "-std=c11", "-O2", "-I", build, "-I", (build / "src").resolve(),
               source, build / "libswscale/libswscale.a", build / "libavutil/libavutil.a"]
    if link:
        command += ["-L", link]
    for lib in ("swscale", "avutil"):
        command += shlex.split(config["EXTRALIBS-" + lib])
    subprocess.run([*command, "-o", target], check=True)


def cases():
    planar_rgb = ["gbrp", "gbrap"]
    packed_rgb = ["rgb24", "bgr24", "rgba", "argb", "bgra", "abgr"]
    pairs = list(itertools.product(planar_rgb, packed_rgb)) + list(itertools.product(packed_rgb, planar_rgb))
    for sub, uv, vu in (("420", "nv12", "nv21"), ("444", "nv24", "nv42")):
        yuv, yuva = "yuv" + sub + "p", "yuva" + sub + "p"
        pairs.extend(itertools.product((yuv, yuva), (uv, vu)))
        pairs.extend(itertools.product((uv, vu), (yuv,)))
    # Equal positive pitches exercise FFmpeg's bulk plane-copy padding.
    pairs.extend((fmt, fmt) for fmt in ("gray", "yuv420p", "gbrp", "rgba"))
    for sf, df in pairs:
        for w, h, pad in ((1, 1, 0), (5, 3, 7), (17, 8, 17), (34, 17, 32)):
            for si, di in ((0, 0), (15, 0), (0, 15), (5, 10), (15, 15)):
                for split, bottom in ((0, 0), (2, 0), (2, 1)) if h > 2 else ((0, 0),):
                    yield sf, df, w, h, si, di, pad, split, bottom, w, h, 16
    scales = (("gray", "gray"), ("gray", "gray16le"), ("gray16be", "gray"),
              ("gray16le", "gray16be"), ("grayf32le", "gray"), ("gbrp", "yuv420p"),
              ("rgb24", "yuv444p16le"), ("yuv420p10be", "yuv422p"),
              ("yuv420p", "yuv444p"), ("gbrp16be", "gbrp16le"),
              ("yuv420p", "yuv420p9be"), ("yuv444p10le", "yuv444p10be"),
              ("yuv444p16le", "yuv422p12le"), ("yuv422p", "yuv444p14be"))
    for sf, df in scales:
        for w, h, dw, dh in ((7, 3, 15, 7), (35, 18, 9, 14), (16, 9, 25, 13)):
            for si, di, split in ((0, 0, 0), (15, 0, 2), (0, 15, 0), (5, 10, 2)):
                for flags in (2, 4, 16, 512):  # bilinear, bicubic, point, Lanczos
                    yield sf, df, w, h, si, di, 32, split, 0, dw, dh, flags


def run(stock, vive):
    frames = 0
    for cpu in ("0", "1"):
        expected = subprocess.check_output([stock, cpu, "palette"])
        actual = subprocess.check_output([vive, cpu, "palette"])
        if expected != actual:
            raise ValueError(f"public palette conversion differs with CPU dispatch {cpu}")
        with ExitStack() as stack:
            pair = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in (stock, vive)]
            try:
                for spec in cases():
                    data = []
                    for proc in pair:
                        proc.stdin.write((" ".join(map(str, spec)) + "\n").encode())
                        proc.stdin.flush()
                        prefix = proc.stdout.read(8)
                        if len(prefix) != 8:
                            raise RuntimeError(f"{proc.args} exited {proc.poll()} for {spec}")
                        size, = struct.unpack("=Q", prefix)
                        data.append(proc.stdout.read(size))
                    if data[0] != data[1]:
                        off = next(i for i, pair_bytes in enumerate(zip(*data)) if pair_bytes[0] != pair_bytes[1])
                        raise ValueError(f"{spec}, CPU dispatch {cpu}, byte {off}: stock {data[0][off]}, Vive {data[1][off]}")
                    frames += 1
            finally:
                for proc in pair:
                    proc.stdin.close()
            for proc in pair:
                if proc.wait():
                    raise RuntimeError(f"{proc.args} exited {proc.returncode}")
    return {"frames": frames, "cpu_dispatch": ["scalar", "native"], "palette": ["packed24", "packed32"],
            "compared": "sws_scale return values, entire destination allocations and canaries"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-sws-") as tmp:
        exes = [Path(tmp) / name for name in ("stock", "vive")]
        probe(args.stock.resolve(), exes[0], args.cc, None)
        probe(args.vive.resolve(), exes[1], args.cc, args.link.resolve())
        print(json.dumps(run(*exes), indent=2))
