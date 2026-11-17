"""Compare each Surface reference-picture operation with pinned FFmpeg state."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, archive, cc):
    libs = [stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a"]
    with tempfile.TemporaryDirectory() as directory:
        for family in ("syntax", "lists", "marking", "store"):
            binary = Path(directory) / family
            subprocess.run([cc, "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H",
                            "-I", stock, "-I", stock / "src", "-I", HERE, HERE / f"{family}_check.c",
                            archive, *libs, "-lpthread", "-lm", "-lz", "-o", binary], check=True)
            subprocess.run([binary], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured and built unmodified FFmpeg directory")
    parser.add_argument("archive", type=Path, help="libvive_avc_dpb.a from the Surface build")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    opts = parser.parse_args()
    check(opts.stock.resolve(), opts.archive.resolve(), opts.cc)
