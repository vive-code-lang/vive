"""Compare SVQ3 macroblock decisions, caches and partially decoded blocks against stock."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    src = (stock / "src").resolve()
    text = (src / "libavcodec/svq3.c").read_text()
    prefix = text[:text.index("static const uint8_t svq3_scan")]
    tables = text[text.index("static const uint8_t svq3_pred_0"):text.index("static const struct {", text.index("svq3_pred_1"))]
    macroblock = text[text.index("static int svq3_decode_mb("):text.index("static int svq3_decode_slice_header(")]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "stock_context.h").write_text(prefix + tables)
        (work / "stock_macroblock.h").write_text(macroblock)
        for cached in (0, 1):
            for unchecked in (0, 1):
                exe = work / "check"
                subprocess.run([cc, "-O2", f"-DCACHED_BITSTREAM_READER={cached}",
                                f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I", stock, "-I", src,
                                "-I", src / "libavcodec", "-I", work, "-I", link, HERE / "check.c",
                                link / "libvive_svq3_macroblock.a", stock / "libavcodec/libavcodec.a",
                                stock / "libavutil/libavutil.a", "-lm", "-o", exe], check=True)
                subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("link", type=Path)
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
