"""Regenerate retained row pairs from the original registered PNG corpus."""
import argparse
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "ports/ffmpeg/upstream"))
from qoi_timing import pixels
sys.path.insert(0, str(ROOT / "ports/ffmpeg"))
from png_check import ADAM7

def write(out, pnm):
    for noisy, content in enumerate(("repeating-rgba", "noisy-reference")):
        for width, height in ((128, 96), (512, 384)):
            rgba = pixels(width, height, content, pnm)
            for adam in (0, 1):
                if not adam and not noisy:
                    continue
                for p, (x, y0, dx, dy) in enumerate(ADAM7 if adam else [(0, 0, 1, 1)]):
                    y_values = list(range(y0, height, dy))
                    for kind in range(5):
                        candidates = [j for j in range(len(y_values)) if (p+j) % 5 == kind]
                        picks = [candidates[len(candidates)//2]] if adam else [
                            candidates[(len(candidates)-1)*i//3] for i in range(4)]
                        for j in picks:
                            def row(y):
                                return b"".join(rgba[4*(y*width+i):4*(y*width+i+1)]
                                                for i in range(x, width, dx))
                            current = row(y_values[j])
                            previous = row(y_values[j-1]) if j else bytes(len(current))
                            out.write(struct.pack("<HBBBBH", width, noisy, adam, p, kind, len(current)))
                            out.write(previous)
                            out.write(current)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="FFmpeg n8.1.1 tests/reference.pnm")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("wb") as stream:
        write(stream, args.reference)
