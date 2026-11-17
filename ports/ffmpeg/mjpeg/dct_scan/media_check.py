"""Compare configured DCT decoders through complete frames and reduced IDCT sizes."""
import argparse
from pathlib import Path
import subprocess


def frames(ffmpeg, source, lowres):
    args = [ffmpeg, "-nostdin", "-v", "error", "-threads", "1", "-lowres", str(lowres),
            "-i", source, "-map", "0:v:0", "-frames:v", "16", "-threads", "1",
            "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    return subprocess.run(args, capture_output=True, check=True).stdout


def compare(stock, vive, files):
    cases = total = 0
    for source in files:
        for lowres in range(4):
            expected = frames(stock, source, lowres)
            assert expected, (source, lowres, "stock produced no pixels")
            assert frames(vive, source, lowres) == expected, (source, lowres)
            cases += 1
            total += len(expected)
    print(f"{cases} registered decodes with lowres 0 through 3 matched on {total} output bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--vive", required=True, type=Path)
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve(), args.files)
