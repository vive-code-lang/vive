"""Rebuild the video fixtures from their original data generators and stock codec."""
import argparse
import gzip
from pathlib import Path
import random
import runpy
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from png_fixture import ROOT, write as write_png

def main(ffmpeg, reference, out):
    out.mkdir(parents=True, exist_ok=True)
    source = ROOT / "ports/ffmpeg"
    capture = gzip.decompress((source / "results/h264-idct/residuals.bin.gz").read_bytes())
    records = [capture[i:i + 101] for i in range(0, len(capture), 101)]
    with (out / "idct-capture.bin").open("wb") as stream:
        for mode in (0, 1):
            selected = [r for r in records if r[0] == mode]
            for i in range(128):
                stream.write(selected[i * len(selected) // 128])

    cyuv = runpy.run_path(str(source / "cyuv/pixels.py"))["pixels"]
    rng = random.Random(2264)
    with (out / "cyuv-cases.bin").open("wb") as stream:
        for codec, width, raw in (("cyuv", 176, False), ("aura", 160, False), ("cyuv", 176, True)):
            height = 4
            n = 2 * width * height if raw else 48 + 3 * (width // 4) * height
            for _ in range(8):
                packet = rng.randbytes(n)
                stream.write(packet)
                stream.write(cyuv(codec, width, height, packet))

    sys.path.insert(0, str(source / "upstream"))
    from qoi_timing import pixels
    for label, content in (("repeating", "repeating-rgba"), ("noisy", "noisy-reference")):
        rgba = pixels(128, 96, content, reference)[:128 * 12 * 4]
        encoded = subprocess.run(
            [ffmpeg, "-v", "error", "-f", "rawvideo", "-pixel_format", "rgba", "-video_size", "128x12",
             "-i", "pipe:0", "-frames:v", "1", "-c:v", "qoi", "-f", "image2pipe", "pipe:1"],
            input=rgba, check=True, capture_output=True).stdout
        (out / f"qoi-{label}.qoi").write_bytes(encoded)
        (out / f"qoi-{label}.rgba").write_bytes(rgba)
    with (out / "png-scanlines.bin").open("wb") as stream:
        write_png(stream, reference)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", type=Path, required=True)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    main(args.ffmpeg, args.reference, args.out)
