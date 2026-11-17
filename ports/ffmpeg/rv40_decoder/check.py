"""Compare RV40 syntax and filter callbacks with FFmpeg on valid and malformed inputs."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, link, cc):
    src = (stock / "src").resolve()
    old = (src / "libavcodec/rv40.c").read_text()
    shared = (src / "libavcodec/rv34.c").read_text()
    begin = shared.index("int ff_rv34_get_start_offset(")
    end = shared.index("\n}", begin) + 2
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        (directory / "stock_rv40.h").write_text(old[:old.index("static av_cold int rv40_decode_init")] +
                                               '\n#include "rv34data.h"\n' + shared[begin:end])
        exe = directory / "check"
        for cached in (0, 1):
            for unchecked in (0, 1):
                flags = [f"-DCACHED_BITSTREAM_READER={cached}", f"-DUNCHECKED_BITSTREAM_READER={unchecked}"]
                subprocess.run([cc, "-O2", "-DHAVE_AV_CONFIG_H", "-Wno-pointer-sign", *flags, "-I", stock, "-I", src,
                                "-I", src / "libavcodec", "-I", link, "-I", directory,
                                Path(__file__).with_suffix(".c"), link / "libvive_rv40_decoder.a",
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
