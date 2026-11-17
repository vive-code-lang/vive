"""Compare six registered decoder transform adapters with their FFmpeg 8.1.1 originals."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, link, cc):
    source = (stock / "src").resolve()
    decoder = (source / "libavcodec/svq3.c").read_text()
    begin = decoder.index("static const uint32_t svq3_dequant_coeff")
    end = decoder.index("static inline int svq3_decode_block", begin)
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        (directory / "stock_svq3.h").write_text(decoder[begin:end])
        exe = directory / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", source, "-I", directory, "-I", link,
                        Path(__file__).with_suffix(".c"), link / "libvive_rv34_transform.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                        "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
