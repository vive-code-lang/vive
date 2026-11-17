"""Compare all pinned Bayer mosaics and check the output plane boundaries."""
import argparse
from collections import Counter
from contextlib import ExitStack
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.frame_checks import matching_frames, record, visible_pixels
from swscale.registered.check import probe


def formats():
    rgb48 = "rgb48le" if sys.byteorder == "little" else "rgb48be"
    for pattern in ("bggr", "rggb", "gbrg", "grbg"):
        for depth in ("8", "16le", "16be"):
            for dst in ("rgb24", rgb48, "yuv420p"):
                yield "bayer_" + pattern + depth, dst


def cases():
    for src, dst in formats():
        for w, h in ((1, 2), (2, 2), (3, 3), (5, 8), (6, 6), (9, 8), (17, 12)):
            for si, di, layout, split, bottom, dynamic, matrix in (
                (0, 0, 1, 0, 0, 0, 5), (1, 15, 1, 0, 0, 0, 1),
                (0, 0, 2, 0, 0, 0, 1), (1, 5, 0, 0, 0, 0, 5),
                (0, 0, 1, 0, 0, 1, 1), (0, 0, 1, 2, 0, 0, 5),
                (1, 15, 1, 2, 1, 0, 1),
            ):
                if split and h - split < 2:
                    continue
                yield src, dst, w, h, si, di, layout, split, bottom, dynamic, matrix


def cascades():
    sources = sorted({src for src, _ in formats()})
    for src in sources:
        for dst in ("rgb24", "gray", "yuv444p"):
            for dynamic in (0, 1):
                yield src, dst, 14, 8, 11, 7, 2, 0, dynamic, 0, 0


def padding_writes(response):
    size, = struct.unpack_from("=Q", response, 8)
    visible, raw = response[16:16 + size], response[16 + size:]
    return (len(raw) - raw.count(0xd9)) - (len(visible) - visible.count(0xd9))


def run(stock, vive):
    counts = Counter()
    for cpu in ("0", "1"):
        with ExitStack() as stack:
            old, new = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                        for exe in (stock, vive)]
            try:
                for case in cases():
                    src, dst, w, h, si, di, layout, split, bottom, dynamic, matrix = case
                    # Stock's V iterator assumes U's pitch. Its packed 16-bit
                    # iterator also measures the pitch in whole words. Use a
                    # stock frame with matching, even pitches as the pixel oracle.
                    oracle = (*case[:5], 15 if di == 15 else 0, 1, *case[7:])
                    a, b = record(old, oracle), record(new, case)
                    if min(struct.unpack_from("=ii", a)) < 0 or a[:8] != b[:8]:
                        raise ValueError(f"public return differs for {case}: {a[:8]!r} / {b[:8]!r}")
                    left, right = visible_pixels(a), visible_pixels(b)
                    if left != right:
                        at = next(i for i, (x, y) in enumerate(zip(left, right)) if x != y)
                        raise ValueError(f"{case}, CPU {cpu}, visible offset {at}: {left[at]} / {right[at]}")
                    if padding_writes(b):
                        raise ValueError(f"Vive wrote outside active pixels for {case}, CPU {cpu}")
                    counts["sws_scale_frame" if dynamic else "sws_scale"] += 1
                    counts["stock_padding_writes_in_frames"] += bool(padding_writes(a))
            finally:
                old.stdin.close()
                new.stdin.close()
            for proc in (old, new):
                if proc.wait(): raise RuntimeError(f"{proc.args} exited {proc.returncode}")
    for src, dst in formats():
        for offset in (0, 4, -4):
            for reverse in (0, 1):
                args = ["alias", src, dst, str(offset), str(reverse)]
                a, b = (subprocess.check_output([exe, *args]) for exe in (stock, vive))
                if a != b:
                    at = next(i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1])
                    raise ValueError(f"overlapping {args}, byte {at}: {a[at]} / {b[at]}")
                counts["overlapping"] += 1
    for mode in ("guard-rgb", "guard-chroma"):
        status = [subprocess.run([exe, mode]).returncode for exe in (stock, vive)]
        if status != [77, 0]:
            raise ValueError(f"{mode}: expected a stock guard fault and correct Vive pixels, got {status}")
    return {"format_pairs": 36, "cpu": ["scalar", "native"], **counts,
            "guarded_output": ["odd RGB24 right edge", "independent V pitch"]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("stock", "vive", "link"):
        p.add_argument("--" + k, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-bayer-") as temp:
        pairs = {}
        for name, source in (("bayer", HERE / "probe.c"), ("resize", HERE.parent / "resize_probe.c")):
            pair = []
            for kind, build, link in (("stock", args.stock, None), ("vive", args.vive, args.link)):
                exe = Path(temp) / (kind + "-" + name)
                probe(build.resolve(), exe, args.cc, link, source=source)
                pair.append(exe)
            pairs[name] = pair
        result = run(*pairs["bayer"])
        result["resized_or_converted"] = sum(1 for _ in matching_frames(*pairs["resize"], cascades))
        print(json.dumps(result, indent=2))
