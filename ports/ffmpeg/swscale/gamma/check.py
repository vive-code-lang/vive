"""Compare public gamma-correct scaling with a separately linked stock FFmpeg."""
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
from swscale.frame_checks import record, visible_pixels
from swscale.registered.check import probe


def cases():
    pairs = (("rgb24", "rgb24"), ("rgba", "rgba"), ("rgb24", "rgba64le"),
             ("rgba64le", "rgb24"), ("rgba64be", "rgb48le"), ("gbrp16le", "gbrp16be"),
             ("yuv420p", "rgba"), ("gray", "gray"))
    for src, dst in pairs:
        for sw, sh, dw, dh in ((9, 7, 16, 12), (35, 18, 9, 14)):
            for flags in (2, 4):
                for dynamic, split, reverse in ((0, 0, 0), (0, 0, 1), (0, 2, 0), (1, 0, 0)):
                    for gamma in (0, 1):
                        yield src, dst, sw, sh, dw, dh, flags, gamma, dynamic, split, reverse


def result_rows(data):
    return struct.unpack_from("=ii", data)


def compare(stock, vive, streamed=False):
    counts = Counter()
    for cpu in ("0", "1"):
        previous = None
        with ExitStack() as stack:
            control, candidate = [stack.enter_context(subprocess.Popen([exe,cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                                  for exe in (stock,vive)]
            try:
                for case in cases():
                    gamma, dynamic, split = case[7:10]
                    api = "sws_scale_frame" if dynamic else "sws_scale"
                    expected, actual = (record(proc,case) for proc in (control,candidate))
                    if gamma and split:
                        whole = (*case[:9],0,case[10])
                        raw = result_rows(expected)
                        counts["stock_split_refusals"] += min(raw) < 0
                        expected = record(control,whole)
                        if streamed:
                            parts = result_rows(actual)
                            if min(parts) < 0 or sum(parts) != result_rows(expected)[0]:
                                raise ValueError(f"CPU {cpu}, {case}, streamed rows {parts}, whole {result_rows(expected)}")
                            counts["streamed_against_one_shot"] += 1
                            # The first two integers count rows per call. The rest
                            # contains all visible data, plane allocations and guards.
                            expected = actual[:8] + expected[8:]
                        else:
                            if result_rows(actual) != raw:
                                raise ValueError(f"CPU {cpu}, {case}, stock legacy returns {raw}, Vive {result_rows(actual)}")
                            actual = record(candidate,whole)
                            counts["native_split_return_controls"] += 1
                    if expected != actual:
                        off = next((i for i,(a,b) in enumerate(zip(expected,actual)) if a!=b), min(len(expected),len(actual)))
                        raise ValueError(f"CPU {cpu}, {case}, offset {off}: stock {expected[off:off+8]!r}, Vive {actual[off:off+8]!r}")
                    counts[api] += 1
                    if gamma:
                        counts[api + "_gamma_changes_pixels"] += visible_pixels(actual) != previous
                    else:
                        previous = visible_pixels(actual)
            finally:
                control.stdin.close()
                candidate.stdin.close()
            codes = control.wait(), candidate.wait()
            if any(codes):
                raise RuntimeError(f"gamma probes exited {codes}")
    if not counts["sws_scale_gamma_changes_pixels"]:
        raise RuntimeError("gamma-enabled stock scaling produced the same pixels as every disabled control")
    return dict(counts)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-gamma-") as temp:
        stock, vive = (Path(temp) / n for n in ("stock", "vive"))
        for build, target, link in ((args.stock, stock, None), (args.vive, vive, args.link)):
            probe(build.resolve(), target, args.cc, link, source=HERE.parent / "resize_probe.c")
        config = (args.vive / "ffbuild/config.mak").read_text().splitlines()
        print(json.dumps(compare(stock, vive, "CONFIG_LIBVIVE_SWS_LEGACY=yes" in config), indent=2))
