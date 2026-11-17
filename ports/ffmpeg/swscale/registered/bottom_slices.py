"""Read odd subsampled frames bottom first with tight public AVFrame storage."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from swscale.registered.check import probe, run


def cases():
    for fmt in ("yuv420p", "yuva420p", "yuv420p10le", "yuv410p", "yuv440p", "nv12"):
        for w, h in ((5, 9), (34, 17), (67, 33)):
            for ss, ds in ((0, 0), (15, 0), (0, 15), (5, 10)):
                yield fmt, fmt, w, h, ss, ds, 32, -4, 1, w, h, 16


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-sws-bottom-") as tmp:
        stock, vive = (Path(tmp) / n for n in ("stock", "vive"))
        flags = ("-fsanitize=address", "-fno-omit-frame-pointer")
        probe(args.stock.resolve(), stock, args.cc, None, cflags=flags)
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), cflags=flags)
        print(json.dumps(run(stock, vive, cases, corrected_slices=True, tight=True), indent=2))
