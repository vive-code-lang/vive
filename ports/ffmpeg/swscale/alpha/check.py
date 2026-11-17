"""Compare every alpha-removal format accepted by pinned FFmpeg 8.1.1."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.frame_checks import matching_frames
from swscale.registered.check import probe, vertical_chroma_step


def formats():
    for src, dst in (("argb", "rgb24"), ("rgba", "rgb24"), ("abgr", "bgr24"), ("bgra", "bgr24"),
                     ("ya8", "gray"), ("gbrap", "gbrp")):
        yield src, dst
    byteorder = "le" if sys.byteorder == "little" else "be"
    for depth in (10, 12, 14, 16):
        for order in ("le", "be"):
            yield f"gbrap{depth}{order}", f"gbrp{depth}{byteorder}"
    for src, dst in (("rgba64", "rgb48"), ("bgra64", "bgr48"), ("ya16", "gray16")):
        for order in ("le", "be"):
            yield src + order, dst + byteorder
    for layout in ("420p", "422p", "444p"):
        yield "yuva" + layout, "yuv" + layout
        for depth in ("9", "10", "16"):
            for order in ("le", "be"):
                yield "yuva" + layout + depth + order, "yuv" + layout + depth + byteorder


def cases():
    for src, dst in formats():
        for mode in (1, 2):  # uniform black or checkerboard
            for w, h in ((1, 1), (5, 3), (34, 35)):
                for si, di, split, bottom in ((0, 0, 0, 0), (15, 5, 0, 0), (5, 10, 2, 0), (10, 15, 2, 1)):
                    if split >= h:
                        continue
                    yield src, dst, w, h, mode, si, di, split, bottom, 0, 0
                yield src, dst, w, h, mode, 0, 0, 0, 0, 1, 0
            for alias in (1, 2, 3):
                yield src, dst, 17, 7, mode, 5, 0, 0, 0, 0, alias


def compare(stock, vive, repaired_bottom=False):
    counts = Counter()

    def inputs(case):
        src, dst, w, h, mode, si, di, split, bottom, dynamic, alias = case
        if bottom and h % vertical_chroma_step(src):
            # The first reversed slice ends in a short chroma group. Stock
            # addresses a whole group before its intermediate plane. Forward
            # delivery of the same slices gives a defined pixel and guard oracle.
            forward = (*case[:8], 0, dynamic, alias)
            counts["corrected_bottom_slices" if repaired_bottom else "legacy_forward_controls"] += 1
            return forward, case if repaired_bottom else forward
        return case, case

    for _, case, _ in matching_frames(stock, vive, cases, inputs=inputs):
        counts["sws_scale_frame" if case[-2] else "sws_scale"] += 1
        counts["overlapping"] += bool(case[-1])
    return {"format_pairs": len(list(formats())), "cpu": ["scalar", "native"], **counts}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for option in ("stock", "vive", "link"):
        p.add_argument("--" + option, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-alpha-") as temp:
        stock, vive = (Path(temp) / n for n in ("stock", "vive"))
        for build, target, link in ((args.stock, stock, None), (args.vive, vive, args.link)):
            probe(build.resolve(), target, args.cc, link, source=HERE / "probe.c")
        features = (args.vive / "ffbuild/config.mak").read_text().splitlines()
        repaired = any(name in features for name in ("CONFIG_LIBVIVE_SWSCALE=yes", "CONFIG_LIBVIVE_SWS_LEGACY=yes"))
        print(json.dumps(compare(stock, vive, repaired), indent=2))
