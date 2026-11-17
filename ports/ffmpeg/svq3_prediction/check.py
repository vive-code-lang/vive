"""Compare FFmpeg SVQ3 motion state, returned faults, reconstructed blocks and all three planes."""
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
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        upstream = (src / "libavcodec/svq3.c").read_text()
        (directory / "stock_prediction.h").write_text(upstream[:upstream.index("static int svq3_decode_mb(")])
        for cached in (0, 1):
            for unchecked in (0, 1):
                obj, exe = directory / "check.o", directory / "check"
                subprocess.run([cc, "-O2", "-DHAVE_AV_CONFIG_H", f"-DCACHED_BITSTREAM_READER={cached}",
                                f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I", stock, "-I", src,
                                "-I", src / "libavcodec", "-I", directory, "-I", link, "-c", HERE / "check.c", "-o", obj], check=True)
                relink(stock, obj, exe, [link / "libvive_svq3_prediction.a"], probe=True)
                subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("link", type=Path)
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
