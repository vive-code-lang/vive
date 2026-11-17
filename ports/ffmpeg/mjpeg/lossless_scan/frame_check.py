"""Compare registered predictive JPEG decoders with independently encoded sample planes."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from lossless_fixtures import lossless


def decode(ffmpeg, packet):
    return subprocess.run([ffmpeg, "-nostdin", "-v", "error", "-threads", "1", "-f", "image2pipe",
                           "-c:v", "mjpeg", "-i", "pipe:0", "-frames:v", "1", "-c:v", "rawvideo",
                           "-threads", "1", "-f", "rawvideo", "pipe:1"],
                          input=packet, stdout=subprocess.PIPE, check=True).stdout


def check(stock, vive):
    cases = size = 0
    for count in (1, 3, 4):
        for mode in range(1, 8):
            for precision, point in ((8, 0), (9, 0), (12, 2), (16, 1)):
                encoded, expected, _ = lossless(19, 11, [(1, 1)] * count, predictor=mode,
                                                precision=precision, pt=point, restart_rows=2)
                args = count, mode, precision, point
                assert decode(stock, encoded) == expected, args
                assert decode(vive, encoded) == expected, args
                size += len(expected)
                cases += 1
    print(f"{cases} registered SOF3 cases, {size} independently predicted output bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--vive", required=True, type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.vive.resolve())
