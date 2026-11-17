"""Compare Sorenson residual decoding with the original run-level decoder."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, link, cc):
    src = (stock / "src").resolve()
    old = (src / "libavcodec/svq3.c").read_text()
    tables = old[old.index("static const uint8_t svq3_scan"):old.index("static const uint32_t svq3_dequant_coeff")]
    body = old[old.index("static inline int svq3_decode_block"):old.index("static av_always_inline int\nsvq3_fetch_diagonal_mv")]
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        (directory / "stock_block.h").write_text(tables + body)
        exe = directory / "check"
        for cached in (0, 1):
            for unchecked in (0, 1):
                subprocess.run([cc, "-O2", "-DHAVE_AV_CONFIG_H", "-Wno-shift-op-parentheses",
                                f"-DCACHED_BITSTREAM_READER={cached}", f"-DUNCHECKED_BITSTREAM_READER={unchecked}",
                                "-I", stock, "-I", src, "-I", src / "libavcodec", "-I", link, "-I", directory,
                                Path(__file__).with_suffix(".c"), link / "libvive_svq3_decoder.a",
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
