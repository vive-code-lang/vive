"""Compare traversals against the original FFmpeg tree with observable leaf callbacks."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    upstream = (stock / "src").resolve()
    body = (upstream / "libavcodec/hevc/hevcdec.c").read_text()
    first = body.index("static void set_deblocking_bypass(")
    end = body.index("static int hls_pcm_sample(", first)
    with tempfile.TemporaryDirectory() as work:
        temp = Path(work)
        (temp / "stock_tree.h").write_text(body[first:end])
        exe = temp / "check_tree"
        subprocess.run([cc, "-O2", "-I", stock, "-I", upstream, "-I", upstream / "libavcodec",
                        "-I", temp, "-I", link, HERE / "check.c", link / "libvive_hevc_tree.a",
                        stock / "libavutil/libavutil.a", "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
