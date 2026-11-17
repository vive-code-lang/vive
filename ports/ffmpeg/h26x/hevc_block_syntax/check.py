"""Compare Surface SAO parameter handling with the pinned stock function and a scripted CABAC reader."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path, help="configured stock FFmpeg build directory")
    p.add_argument("library", type=Path, help="libvive_hevc_block_syntax.a")
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    stock = a.stock.resolve()
    src = (stock / "src").resolve()
    source = (src / "libavcodec/hevc/hevcdec.c").read_text()
    start = source.index("#define CTB(tab, x, y)")
    end = source.index("#undef CTB", start) + len("#undef CTB")
    with tempfile.TemporaryDirectory() as tmp:
        where = Path(tmp)
        (where / "stock_sao.inc").write_text(source[start:end] + "\n")
        exe = where / "check"
        subprocess.run([a.cc, "-O2", "-I", where, "-I", HERE, "-I", stock, "-I", src,
                        "-I", src / "libavcodec", HERE / "check.c", a.library, "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
