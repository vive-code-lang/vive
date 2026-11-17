"""Compare registered LSE decoding on exact byte spans with the original padded FFmpeg caller."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avclient import client_link


def compare(stock, vive, work, extra=()):
    work.mkdir(parents=True, exist_ok=True)
    original = work / "original-jpegls.o"
    link = client_link(vive)
    subprocess.run([link[0], "-std=gnu11", "-O2", "-DHAVE_AV_CONFIG_H", "-I.", "-Isrc",
                    "-Dff_jpegls_decoder=original_decoder", "-Dff_jpegls_decode_lse=original_lse",
                    "-Dff_jpegls_decode_picture=original_picture", "-c",
                    "src/libavcodec/jpeglsdec.c", "-o", original], cwd=stock, check=True)
    exe = work / "lse-check"
    link[link.index("ffprobe_g")] = str(exe)
    link[1:1] = ["-O2", "-I.", "-Isrc", str(HERE / "check.c"), str(original), *extra]
    subprocess.run(link, cwd=vive, check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    options = parser.parse_args()
    compare(options.stock.resolve(), options.vive.resolve(), options.work.resolve())
