"""Recreate the four independent 160x128 field-coded H.264 test streams."""
import argparse
from pathlib import Path
import re
import struct
import subprocess

WIDTH, HEIGHT, FRAMES = 160, 128, 72
COMMON = ("threads=1:scenecut=0:keyint=3:min-keyint=3:bframes=0:interlaced=1:tff=1:"
          "constrained-intra=1:weightp=0:aud=1:repeat-headers=1:")
CASES = (
    ("yuv420p", "cabac=0:analyse=none:8x8dct=0", 10, "mbaff420-top"),
    ("yuv420p", "cabac=0:analyse=all:8x8dct=1:slices=3", 14, "mbaff420-left"),
    ("yuv422p10le", "cabac=0:analyse=none:8x8dct=0", 1, "mbaff422-lower"),
    ("yuv422p10le", "cabac=1:analyse=all:8x8dct=1", 5, "mbaff422-upper"),
)


def sample(x, y, frame, component):
    mx, my = x // 16, y // 16
    bx, by = x // 32, y // 32
    pattern = (bx + 3 * by + frame // 4 + component) % 6
    if pattern == 0:
        value = (x + (frame + (y & 1) * 7) * 3) * 11 ^ y // 2 * 13
    elif pattern == 1:
        value = mx * 31 + y // 4 * 11 + 30 + frame // 3 * 27
    elif pattern == 2:
        value = bx * 31 + by * 55 + ((y & 1) * 53 if bx % 2 else 0) + 7 * frame
    elif pattern == 3:
        value = x * 16777619 ^ y * 331 ^ frame * 971
    elif pattern == 4:
        value = (x + (frame if y & 1 else -frame)) // 3 * 21 ^ y * 5
    else:
        value = mx * 17 + my * 23 + (frame // 4 + mx) % 4 * 37
    return value & 255


def raw(fmt):
    data = bytearray()
    for frame in range(FRAMES):
        for component in range(3):
            width = WIDTH // 2 if component else WIDTH
            height = HEIGHT // 2 if component and fmt == "yuv420p" else HEIGHT
            for y in range(height):
                for x in range(width):
                    value = sample(x, y, frame, component)
                    if fmt == "yuv420p":
                        data.append(value)
                    else:
                        data.extend(struct.pack("<H", (value << 2) + (frame & 3)))
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--encoder", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    for fmt in ("yuv420p", "yuv422p10le"):
        pixels = raw(fmt)
        for pixel_format, options, gop, name in CASES:
            if fmt != pixel_format:
                continue
            stream = subprocess.run(
                [a.encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", fmt, "-s", f"{WIDTH}x{HEIGHT}",
                 "-r", "20", "-i", "pipe:0", "-c:v", "libx264", "-profile:v",
                 "high" if fmt == "yuv420p" else "high422", "-pix_fmt", fmt, "-crf", "24",
                 "-x264-params", COMMON + options, "-f", "h264", "pipe:1"],
                input=pixels, capture_output=True, check=True).stdout
            # AUDs delimit access units. The encoded GOPs begin with headers and an IDR.
            aud = [m.start() for m in re.finditer(b"\x00\x00(?:\x00)?\x01\x09", stream)]
            assert len(aud) == FRAMES
            (a.out / (name + ".h264")).write_bytes(stream[aud[3*gop]:aud[3*(gop+1)]])


if __name__ == "__main__":
    main()
