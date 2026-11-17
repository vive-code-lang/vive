"""Compare progressive scans, warning/error order and IDCT dispatch with stock FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avclient import client_link


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "link", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    a = parser.parse_args()
    stock, link, work = a.stock.resolve(), a.link.resolve(), a.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    exe = work / "progressive-ac"
    cmd = client_link(stock)
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[1:1] = ["-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec", "-I.", "-Isrc",
                f"-I{link}", HERE / "check.c", link / "libvive_mjpeg_dct_scan.a"]
    subprocess.run(cmd, cwd=stock, check=True)
    subprocess.run([exe], check=True)
