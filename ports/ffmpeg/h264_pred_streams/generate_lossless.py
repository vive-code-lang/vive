"""Recreate the lossless 8-bit H.264 predictor-add streams and their original pixels."""
import argparse
from pathlib import Path
import subprocess

WIDTH, HEIGHT, FRAMES = 96, 80, 8
FIXTURES = (("lossless-420-x264-142", "yuv420p"), ("lossless-422-x264-164", "yuv422p"))


def source_pixels(fmt):
    out = bytearray()
    for t in range(FRAMES):
        for c in range(3):
            rows = HEIGHT if not c or fmt == "yuv422p" else HEIGHT // 2
            cols = WIDTH if not c else WIDTH // 2
            for y in range(rows):
                for x in range(cols):
                    style = t // 2 if t < 4 else (x // 16 + y // 16 + t // 2 + c) % 4
                    if style == 0:
                        value = (x * 13 ^ (x >> 1) * 43) + 17 * c + t
                    elif style == 1:
                        value = (y * 19 ^ (y >> 2) * 29) + 27 * c + t
                    elif style == 2:
                        value = ((x * 3 + y) // 8) * 21 + 37 * ((x // 16 + 2 * (y // 16)) % 3) + 31*c + t
                    else:
                        value = x * 11 + y * 17 + (x+y) // 7 * 15 + 29*c + t
                    out.append(value & 255)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--legacy-x264", type=Path, required=True, help="x264 core 142 CLI")
    p.add_argument("--ffmpeg", type=Path, required=True, help="FFmpeg with libx264 core 164")
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    for name, fmt in FIXTURES:
        target = a.out / (name + ".h264")
        if fmt == "yuv420p":
            cmd = [a.legacy_x264, "--input-csp", "i420", "--input-res", "96x80", "--fps", "20",
                   "--frames", "8", "--threads", "1", "--keyint", "1", "--min-keyint", "1",
                   "--scenecut", "0", "--qp", "0", "--partitions", "all", "--8x8dct",
                   "--output", target, "-"]
        else:
            cmd = [a.ffmpeg, "-v", "error", "-y", "-f", "rawvideo", "-pix_fmt", fmt, "-s", "96x80",
                   "-r", "20", "-i", "pipe:0", "-c:v", "libx264", "-pix_fmt", fmt, "-qp", "0",
                   "-x264-params", "keyint=1:min-keyint=1:scenecut=0:threads=1:8x8dct=1:analyse=all",
                   "-f", "h264", target]
        subprocess.run(cmd, input=source_pixels(fmt), check=True)


if __name__ == "__main__":
    main()
