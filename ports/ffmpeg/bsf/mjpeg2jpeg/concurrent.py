"""Open independent registered JFIF filters together and retain every output through context teardown."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_build import SAN
from upstream.avclient import client_link


def grade(product, stock_ffmpeg, original, work, sanitize):
    work.mkdir(parents=True, exist_ok=True)
    encoded = subprocess.check_output([stock_ffmpeg, "-nostdin", "-v", "error", "-i", original,
                                       "-c:v", "copy", "-bsf:v", "mjpeg2jpeg", "-f", "mjpeg", "pipe:1"])
    expected = work / "expected.jpg"
    expected.write_bytes(encoded)
    binary = work / "concurrent"
    flags = client_link(product)
    flags[flags.index("ffprobe_g")] = str(binary)
    flags[1:1] = [*(SAN if sanitize else ()), "-pthread", "-I.", "-Isrc", str(HERE/"concurrent.c")]
    subprocess.run(flags, cwd=product, check=True)
    for _ in range(8):
        subprocess.run([binary, original, expected], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("product","stock-ffmpeg","original","work"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--sanitize", action="store_true")
    a=p.parse_args()
    grade(a.product.resolve(), a.stock_ffmpeg.resolve(), a.original.resolve(), a.work.resolve(), a.sanitize)
