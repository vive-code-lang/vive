"""Compare complete sws_scale allocations for packed RGB and four-byte shuffles."""
import argparse
from contextlib import ExitStack
import itertools
import json
import subprocess
from tempfile import TemporaryDirectory
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from registered.check import probe, run


def cases():
    packed = ["rgb24", "bgr24", "rgba", "argb", "bgra", "abgr"]
    low = [channel + str(depth) + endian for channel in ("rgb", "bgr")
           for depth in (444, 555, 565) for endian in ("le", "be")]
    wide = [name + endian for name in ("rgb48", "bgr48", "rgba64", "bgra64") for endian in ("le", "be")]
    yuva = ["ayuv", "vuya", "uyva"]
    pairs = itertools.chain(itertools.permutations(packed + low, 2), itertools.permutations(wide, 2),
                            itertools.product(("x2rgb10le", "x2bgr10le"), wide),
                            itertools.product(yuva, yuva + ["vuyx"]))
    for src, dst in pairs:
        for width, height, pad, si, di, split, bottom in (
                (1, 1, 0, 0, 0, 0, 0), (7, 3, 11, 1, 0, 0, 0), (16, 4, 0, 0, 0, 2, 0),
                (33, 5, 16, 0, 1, 2, 1), (68, 3, 17, 1, 1, 2, 0)):
            yield src, dst, width, height, si, di, pad, split, bottom, width, height, 16


def rows(stock, vive, *options):
    count = 0
    for cpu in ("0", "1"):
        with ExitStack() as stack:
            arms = [stack.enter_context(subprocess.Popen([exe,cpu,*options],stdout=subprocess.PIPE))
                    for exe in (stock,vive)]
            try:
                while True:
                    headers = [arm.stdout.readline() for arm in arms]
                    if headers[0] != headers[1]:
                        raise ValueError(f"row inventories differ: {headers}")
                    if not headers[0]:
                        break
                    name, shape, length = headers[0].decode().split()
                    data = [arm.stdout.read(int(length)) for arm in arms]
                    if data[0] != data[1] or len(data[0]) != int(length):
                        at = next((i for i, pair in enumerate(zip(*data)) if pair[0]!=pair[1]), min(map(len,data)))
                        raise ValueError(f"{name}, {shape}, CPU {cpu}, allocation byte {at}")
                    count += 1
            finally:
                for arm in arms:
                    arm.stdout.close()
            for arm in arms:
                if arm.wait():
                    raise RuntimeError(f"{arm.args} exited {arm.returncode}")
    return count


def observed_workers(cc, link, runtime, tmp):
    objects = []
    for name in ("packed", "wide", "shuffle", "ordered"):
        stem = "sws_rgb_" + name
        obj = tmp / (stem + ".o")
        subprocess.run([cc, "-O2", "-std=c11", "-fPIC", "-I", runtime, "-I", link, "-include",
                        link / "vive_swscale_rgb_shuffle.h", f"-Dvive_{stem}=observed_{name}",
                        "-c", link / (stem + ".c"), "-o", obj], check=True)
        objects.append(obj)
    return objects


def commands(stock, vive):
    cells = [("rgb444le","bgr444be",2), ("rgb555be","rgb565le",2), ("rgb565le","bgra",2),
             ("bgr24","rgb565be",3), ("rgba","abgr",4), ("vuya","uyva",4), ("rgb48be","bgra64le",6),
             ("rgba64le","bgr48be",8), ("x2bgr10le","rgb48be",4)]
    results = []
    for src, dst, step in cells:
        data = bytes((i*73 ^ (i >> 3)*37 ^ i//153) & 255 for i in range(3*35*7*step))
        for dispatch in ("scalar", "native"):
            args = ["-v", "error", *(["-cpuflags", "0"] if dispatch == "scalar" else []),
                    "-f", "rawvideo", "-video_size", "35x7", "-pixel_format", src, "-i", "pipe:0",
                    "-vf", "scale=iw:ih:flags=neighbor", "-frames:v", "3", "-pix_fmt", dst,
                    "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
            expected, actual = [subprocess.check_output([ff, *args], input=data) for ff in (stock, vive)]
            if not expected or expected != actual:
                raise ValueError(f"ffmpeg {src} to {dst} differs with {dispatch} dispatch")
            results.append({"input":src, "output":dst, "dispatch":dispatch, "bytes":len(actual)})
    return results


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stock", type=Path, required=True)
    ap.add_argument("--vive", type=Path, required=True)
    ap.add_argument("--link", type=Path, required=True)
    ap.add_argument("--cc", default="clang")
    ap.add_argument("--runtime", type=Path, help="count successful row calls using the emitted workers and Core runtime")
    ap.add_argument("--cli", action="store_true", help="also run the stock and candidate ffmpeg programs")
    args = ap.parse_args()
    stock, vive, link = (path.resolve() for path in (args.stock, args.vive, args.link))
    with TemporaryDirectory(prefix="sws-rgb-shuffle-") as tmpdir:
        tmp = Path(tmpdir)
        groups = []
        for name, source in (("row", Path(__file__).with_name("row_probe.c")), ("frame", None)):
            exes = []
            for arm, build in (("stock", stock), ("vive", vive)):
                exe = tmp / (arm + name)
                options = {"source":source} if source else {}
                if name == "row" and arm == "vive":
                    options["cflags"] = ["-DVIVE_RGB_BACKED", "-I", link]
                    if args.runtime:
                        options["objects"] = observed_workers(args.cc, link, args.runtime.resolve(), tmp)
                        options["cflags"].append("-DVIVE_RGB_OBSERVE")
                probe(build, exe, args.cc, link if arm == "vive" else None, **options)
                exes.append(exe)
            groups.append(exes)
        checks = rows(*groups[0])
        result = {"row_allocations":checks, "aliased_row_allocations":rows(*groups[0], "alias"),
                  "backed_partial_rows":rows(*groups[0], "partial"),
                  "guarded_byte_counts":rows(*groups[0], "bounded"),
                  **run(*groups[1], cases, backed=True), "raw_visible":run(*groups[1], cases, visible=True)}
        if args.cli:
            result["cli"] = commands(stock / "ffmpeg", vive / "ffmpeg")
        print(json.dumps(result, indent=2))
