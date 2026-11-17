"""Exercise RV34 macroblock bookkeeping and reconstruction against its original caller."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    src = (stock / "src").resolve()
    body = (src / "libavcodec/rv34.c").read_text()
    starts = ("static const int rv34_mb_type_to_lavc", "static int rv34_decode_intra_mb_header",
              "static const int ittrans[9]")
    ends = ("static RV34VLC intra_vlcs", "/** @} */ //bitstream functions", "static int check_slice_end")
    source = "\n".join(body[body.index(a):body.index(z, body.index(a))] for a, z in zip(starts, ends))
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "stock_macroblock.h").write_text(source)
        exe = d / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", src, "-I", src / "libavcodec", "-I", d,
                        "-I", link, HERE / "check.c", link / "libvive_rv34_macroblock.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                        "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("link", type=Path)
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
