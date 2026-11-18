"""Compare checked skip effects with the pinned control, including state at every service call."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compare(stock, archive, cc):
    src = (stock / "src").resolve()
    text = (src / "libavcodec/h264_mvpred.h").read_text()
    start = text.index("av_unused static void decode_mb_skip(")
    end = text.index('\n}', start) + len('\n}')
    body = text[start:end].replace('decode_mb_skip(', 'stock_skip(', 1)
    flags = (stock / "ffbuild/config.mak").read_text().splitlines()
    libs = shlex.split(next(l.split("=", 1)[1] for l in flags if l.startswith("EXTRALIBS-avutil=")))
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        (out / "stock_skip.inc").write_text(body + "\n")
        subprocess.run([cc, "-O2", "-std=c17", "-DHAVE_AV_CONFIG_H", "-I", out, "-I", HERE,
                        "-I", stock, "-I", src, "-I", src / "libavcodec", HERE / "check_order.c",
                        archive, stock / "libavutil/libavutil.a", *libs, "-o", out / "compare"], check=True)
        subprocess.run([out / "compare"], check=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("archive",type=Path)
    parser.add_argument("--cc",default="cc")
    args=parser.parse_args()
    compare(args.stock.resolve(),args.archive.resolve(),args.cc)
