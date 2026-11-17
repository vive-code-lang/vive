"""Compare checked HEVC deblocking decisions with the pinned stock implementation."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, library, cc):
    source = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as temp:
        for name in ("check_ctb", "check_strength"):
            exe = Path(temp) / name
            subprocess.run([cc, "-O2", "-I", stock, "-I", source, "-I", source / "libavcodec",
                            HERE / (name + ".c"), library, stock / "libavcodec/libavcodec.a",
                            stock / "libavutil/libavutil.a", "-lpthread", "-lm", "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock software HEVC build")
    parser.add_argument("library", type=Path, help="libvive_hevc_deblock_control.a")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock, args.library, args.cc)
