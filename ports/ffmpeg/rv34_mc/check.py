"""Compare original and checked RealVideo motion prediction."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    src = (stock / "src").resolve()
    code = (src / "libavcodec/rv34.c").read_text()
    first = code.index("static const int chroma_coeffs")
    last = code.index("/** number of motion vectors", first)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "stock_motion.h").write_text(code[first:last])
        exe = work / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", src, "-I", src / "libavcodec", "-I", work,
                        "-I", link, HERE / "check.c", link / "libvive_rv34_mc.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                        "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("link", type=Path)
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    check(a.stock.resolve(), a.link.resolve(), a.cc)
