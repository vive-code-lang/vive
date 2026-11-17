"""Compare SVQ1 VLC construction, pixels, motion, refusals and complete reader state with upstream."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.native_probe import relink


def check(stock, link, cc):
    src = (stock / "src").resolve()
    raw = (src / "libavcodec/svq1dec.c").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "stock_blocks.h").write_text(raw[:raw.index("static void svq1_parse_string")] +
            raw[raw.index("static av_cold void svq1_static_init"):raw.index("static av_cold int svq1_decode_init")])
        for cached in (0, 1):
            for unchecked in (0, 1):
                obj, exe = work / "check.o", work / "check"
                subprocess.run([cc, "-O2", "-DHAVE_AV_CONFIG_H", f"-DCACHED_BITSTREAM_READER={cached}",
                                f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I", stock, "-I", src,
                                "-I", src / "libavcodec", "-I", work, "-I", link, "-c", HERE / "check.c", "-o", obj], check=True)
                relink(stock, obj, exe, [link / "libvive_svq1_decoder.a"], probe=True)
                subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("link", type=Path)
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    check(a.stock.resolve(), a.link.resolve(), a.cc)
