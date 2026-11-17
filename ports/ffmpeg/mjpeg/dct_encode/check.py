"""Compare registered MJPEG/AMV encoded packets, failure statuses and codec diagnostics."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess


def pixels(fmt, width, height, frames):
    horizontal = 1 if "444" in fmt else 2
    vertical = 2 if "420" in fmt else 1
    cw, ch = (width + horizontal - 1) // horizontal, (height + vertical - 1) // vertical
    return bytes((x * 37 + y * 11 + x * y * (1 + plane) + frame * 43 + plane * 79 +
                  (67 if (x + 2 * y + frame) % 7 == 0 else 0)) & 255
                 for frame in range(frames) for plane, w, h in (
                     (0, width, height), (1, cw, ch), (2, cw, ch))
                 for y in range(h) for x in range(w))


def cases():
    for chroma in ("420", "422", "444"):
        fmt = "yuvj" + chroma + "p"
        for width in (8, 9, 24, 25, 49):
            for mode in ("default", "optimal"):
                yield "blocks", "mjpeg", fmt, width, 35, ["-huffman", mode], True
        for mode in ("default", "optimal"):
            yield "trellis", "mjpeg", fmt, 53, 41, ["-huffman", mode, "-trellis", "1",
                                                    "-force_duplicated_matrix", "1"], True
            yield "slices", "mjpeg", fmt, 61, 83, ["-huffman", mode, "-threads", "3",
                                                   "-thread_type", "slice", "-slices", "3"], True
            yield "frame-thread", "mjpeg", fmt, 41, 27, ["-huffman", mode, "-threads", "2",
                                                        "-thread_type", "frame"], True
        yield "limited", "mjpeg", "yuv" + chroma + "p", 31, 21, [
            "-strict", "unofficial", "-color_range", "mpeg", "-huffman", "optimal"], True
    for height in (16, 17, 32):
        for strict in ("normal", "unofficial"):
            yield "amv", "amv", "yuvj420p", 31, height, ["-strict", strict], height % 16 == 0 or strict == "unofficial"
    for codec in ("amv", "mjpeg"):
        yield "qp-rd", codec, "yuvj420p", 16, 16, ["-mpv_flags", "+qp_rd"], False


def compare(stock, checked):
    def grade(row):
        name, codec, fmt, w, h, options, accepted = row
        src = pixels(fmt, w, h, 3)
        def encode(tool):
            cmd = [tool, "-nostdin", "-v", "error", "-threads", "1", "-f", "rawvideo",
                   "-pix_fmt", fmt, "-s", f"{w}x{h}", "-r", "25", "-i", "pipe:0", "-map", "0:v",
                   "-threads", "1", "-c:v", codec, "-pix_fmt", fmt, "-q:v", "3", "-flags", "+bitexact",
                   *options, "-f", "image2pipe", "pipe:1"]
            result = subprocess.run(cmd, input=src, capture_output=True)
            log = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ PTR", result.stderr)
            return result.returncode, result.stdout, sorted(log.splitlines())

        native, surface = encode(stock), encode(checked)
        assert (native[0], native[2]) == (surface[0], surface[2]), (row, native[0], surface[0], native[2], surface[2])
        if native[1] != surface[1]:
            first = next((i for i, (x, y) in enumerate(zip(native[1], surface[1])) if x != y),
                         min(len(native[1]), len(surface[1])))
            raise AssertionError((row, "first packet difference", first, len(native[1]), len(surface[1])))
        if accepted:
            assert surface[0] == 0 and surface[1], (row, surface[0], surface[2])
        else:
            assert surface[0] != 0 and not surface[1], (row, surface[0], surface[2])
        return dict(case=name, codec=codec, format=fmt, width=w, height=h, options=options,
                    status=surface[0], packet_bytes=len(surface[1]))

    with ThreadPoolExecutor() as pool:
        return list(pool.map(grade, cases()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    rows = compare(args.stock.resolve(), args.checked.resolve())
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(len(rows), "public encodes,", sum(row["packet_bytes"] for row in rows), "encoded bytes")
