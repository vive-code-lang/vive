"""Compare every coefficient, bit cursor, predictor, error and progressive continuation."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def check(stock, link, work):
    work.mkdir(parents=True, exist_ok=True)
    for unchecked in (0, 1):
        for swap in (0, 1):
            exe = work / f"coefficients-{unchecked}-{swap}"
            cmd = client_link(stock)
            cmd[cmd.index("ffprobe_g")] = str(exe)
            cmd[1:1] = ["-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
                        f"-DUNCHECKED_BITSTREAM_READER={unchecked}", f"-DTEST_SWAP={swap}",
                        f"-DNATIVE_BIG={int(sys.byteorder == 'big')}", "-I.", "-Isrc", f"-I{link}",
                        HERE / "check.c", link / "libvive_mjpeg_coefficients.a"]
            subprocess.run(cmd, cwd=stock, check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "link", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    options = parser.parse_args()
    check(options.stock.resolve(), options.link.resolve(), options.work.resolve())
