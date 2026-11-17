"""Compare the registered entropy and context functions in every FFmpeg reader configuration."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avclient import client_link


def check(stock, link, work):
    work.mkdir(parents=True, exist_ok=True)
    for cached in (0, 1):
        for unchecked in (0, 1):
            exe = work / f"entropy-{cached}-{unchecked}"
            command = client_link(stock)
            command[command.index("ffprobe_g")] = str(exe)
            command[1:1] = ["-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
                            f"-DCACHED_BITSTREAM_READER={cached}",
                            f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I.", "-Isrc",
                            f"-I{link}", HERE / "check.c", link / "libvive_jpegls_decode.a",
                            link / "libvive_jpegls_golomb.a"]
            subprocess.run(command, cwd=stock, check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "link", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.link.resolve(), a.work.resolve())
