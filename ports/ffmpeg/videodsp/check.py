"""Compare the stock VideoDSPContext and the checked byte/word edge helpers."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    source = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", source, "-I", link, HERE/"check.c",
                        link/"libvive_videodsp.a", stock/"libavcodec/libavcodec.a",
                        stock/"libavutil/libavutil.a", "-lm", "-o", program], check=True)
        subprocess.run([program], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("link", type=Path)
    p.add_argument("--cc", default="cc")
    a=p.parse_args()
    check(a.stock.resolve(), a.link.resolve(), a.cc)
