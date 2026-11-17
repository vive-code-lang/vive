"""Compare active RV40 prediction callbacks with the upstream portable dispatch."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, link, cc):
    src = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", src, "-I", src / "libavcodec", "-I", link,
                        Path(__file__).with_suffix(".c"), link / "libvive_rv40_dsp.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                        "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
