"""Compare stock and Surface inter prediction against the same observable decoder services."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    src = (stock / "src").resolve()
    text = (src / "libavcodec/hevc/hevcdec.c").read_text()
    begin = text.index("static void hevc_await_progress(")
    end = text.index("static int luma_intra_pred_mode(", begin)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "stock_inter.h").write_text(text[begin:end])
        runner = work / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", src, "-I", src / "libavcodec",
                        "-I", work, "-I", link, HERE / "check.c", link / "libvive_hevc_inter_unit.a",
                        stock / "libavutil/libavutil.a", "-lm", "-o", runner], check=True)
        subprocess.run([runner], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("link", type=Path)
    cli.add_argument("--cc", default="cc")
    args = cli.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
