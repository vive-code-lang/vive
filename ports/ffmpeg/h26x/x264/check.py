"""Check libx264 options and per-frame metadata through the registered codec."""
from pathlib import Path
import argparse
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client
from h26x.x264.options.check import main as compare_options


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    products = (args.stock.resolve(), args.vive.resolve())
    with tempfile.TemporaryDirectory() as tmp:
        traces = []
        for build in products:
            exe = Path(tmp) / "pictures"
            compile_client(build, HERE / "picture_check.c", exe)
            traces.append(subprocess.check_output([exe]))
        if traces[0] != traces[1]:
            raise ValueError("x264 packet, reconstruction or per-frame metadata differed")
        print(f"{len(traces[0]):,} bytes matched across 48 encoded and reconstructed frames and two ROI refusals")
        compare_options(*products, Path(tmp))


if __name__ == "__main__":
    main()
