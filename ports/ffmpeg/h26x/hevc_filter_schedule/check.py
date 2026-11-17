"""Compare both schedulers, with the original FFmpeg functions as independent event oracles."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, library, cc):
    source = (stock / "src").resolve()
    filtering = (source / "libavcodec/hevc/filter.c").read_text()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        (work / "stock_schedule.inc").write_text(filtering[filtering.index("void ff_hevc_hls_filter("):])
        exe = work / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", source, "-I", source / "libavcodec", "-I", work,
                        HERE / "check.c", library, stock / "libavutil/libavutil.a", "-lm", "-lpthread",
                        "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("library", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock, args.library, args.cc)
