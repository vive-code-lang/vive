"""Compare point and color transforms through two registered FFmpeg decoders."""
import argparse
from pathlib import Path
import subprocess


def scan_points(image, point):
    data = bytearray(image)
    start = 0
    while (scan := data.find(b"\xff\xda", start)) >= 0:
        start = scan + 2 + int.from_bytes(data[scan + 2:scan + 4], "big")
        data[start - 1] = point
    return bytes(data)


def decode(binary, data):
    result = subprocess.run([binary, "-nostdin", "-v", "error", "-threads", "1",
                             "-f", "image2pipe", "-c:v", "jpegls", "-i", "pipe:0",
                             "-frames:v", "1", "-c:v", "rawvideo", "-threads", "1",
                             "-f", "rawvideo", "pipe:1"], input=data, capture_output=True)
    return result.returncode, result.stdout


def compare(stock, vive, files):
    changed = set()
    rows = 0
    for path in files:
        image = path.read_bytes()
        for point in (0, 1, 3, 15):
            base = scan_points(image, point)
            native = decode(stock, base)
            for mode in range(6):
                # APP8 stores the four-byte JPEG-LS transformation identifier in wire order.
                sample = base[:2] + b"\xff\xe8\x00\x07mrfx" + bytes([mode]) + base[2:]
                expected = decode(stock, sample)
                assert decode(vive, sample) == expected, (path, point, mode)
                if expected[0] == 0 and expected[1] != native[1]:
                    changed.add(mode)
                rows += 1
    assert changed == {1, 2, 3, 4}, changed
    print(f"{rows} public comparisons, four distinct color transforms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("files", type=Path, nargs="+",
                        help="8-bit RGB line/plane and high-depth gray JPEG-LS pictures")
    args = parser.parse_args()
    compare(args.stock, args.vive, args.files)
