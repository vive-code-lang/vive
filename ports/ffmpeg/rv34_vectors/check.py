"""Compare vector syntax, both MV lists, and ordered prediction against FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    src = (stock / "src").resolve()
    original = (src / "libavcodec/rv34.c").read_text()
    ranges = (("static inline void ZERO8x2", "/** translation of RV30"),
              ("static const uint8_t part_sizes_w", "static const int chroma_coeffs"),
              ("static const int num_mvs", "/** @} */ // mv group"))
    text = "\n".join(original[original.index(a):original.index(b, original.index(a))] for a, b in ranges)
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "stock_vectors.h").write_text(text)
        for cached in (0, 1):
            for unchecked in (0, 1):
                exe = d / "check"
                subprocess.run([cc, "-O2", f"-DCACHED_BITSTREAM_READER={cached}",
                                f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I", stock, "-I", src,
                                "-I", src / "libavcodec", "-I", d, "-I", link, HERE / "check.c",
                                link / "libvive_rv34_vectors.a", stock / "libavcodec/libavcodec.a",
                                stock / "libavutil/libavutil.a", "-lm", "-o", exe], check=True)
                subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("link", type=Path)
    p.add_argument("--cc", default="cc")
    args=p.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
