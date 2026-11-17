"""Compare registered Apple MJPEG-B offsets, partial marker dispatch and frame delivery."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "link", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    stock, link, work = args.stock.resolve(), args.link.resolve(), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    exe = work / "mjpegb-check"
    cmd = client_link(stock)
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[1:1] = ["-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec", "-I.", "-Isrc",
                f"-I{link}", HERE / "check.c", link / "libvive_mjpegb.a"]
    for cached in (0, 1):
        for unchecked in (0, 1):
            options=[f"-DCACHED_BITSTREAM_READER={cached}", f"-DUNCHECKED_BITSTREAM_READER={unchecked}"]
            subprocess.run([cmd[0], *options, *cmd[1:]], cwd=stock, check=True)
            subprocess.run([exe], check=True)
