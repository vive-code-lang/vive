"""Exercise FFmpeg's packed RGB, alpha and Bayer scans with signed frame strides."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def check(stock, link, work):
    work.mkdir(parents=True, exist_ok=True)
    original = (stock / "src/libavcodec/mjpegdec.c").read_text()
    start = original.index("static int ljpeg_decode_rgb_scan(")
    stop = original.index("static int ljpeg_decode_yuv_scan(", start)
    (work / "stock_rgb.inc").write_text(original[start:stop])
    command = client_link(stock)
    exe = work / "rgb-check"
    command[command.index("ffprobe_g")] = str(exe)
    command[1:1] = ["-std=gnu11", "-O2", "-DHAVE_AV_CONFIG_H", "-I.", "-Isrc",
                    f"-I{work}", f"-I{link}", HERE / "rgb_check.c", link / "libvive_mjpeg_lossless.a"]
    subprocess.run(command, cwd=stock, check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "link", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.work.resolve())
