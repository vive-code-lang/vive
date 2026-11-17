"""Compare checked presentation with the pinned decoder's original presentation block."""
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
    unit = (stock / "src/libavcodec/mjpegdec.c").read_text().split("int ff_mjpeg_decode_frame_from_buf(")[1]
    body = unit.split("\nthe_end:\n", 1)[1].split("\nthe_end_no_picture:\n", 1)[0]
    (work / "stock_output.inc").write_text(body)
    exe = work / "frame-output"
    cmd = client_link(stock)
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[1:1] = ["-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec", "-I.", "-Isrc", f"-I{link}",
                f"-I{work}", HERE / "check.c", link / "libvive_mjpeg_output.a"]
    subprocess.run(cmd, cwd=stock, check=True)
    subprocess.run([exe], check=True)
