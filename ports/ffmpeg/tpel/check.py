"""Check the stock and checked FFmpeg third-pixel callback tables on identical guarded blocks."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, candidate, link, cc):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        obj = directory / "tpeldsp.o"
        subprocess.run([cc, "-O2", "-DHAVE_AV_CONFIG_H", "-Dff_tpeldsp_init=tpel_checked_init",
                        "-I", candidate, "-I", candidate / "src", "-I", link,
                        "-c", candidate / "src/libavcodec/tpeldsp.c", "-o", obj], check=True)
        exe = directory / "tpel-check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", stock / "src", Path(__file__).with_suffix(".c"),
                        obj, link / "libvive_tpel.a", stock / "libavcodec/libavcodec.a",
                        stock / "libavutil/libavutil.a", "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.link.resolve(), args.cc)
