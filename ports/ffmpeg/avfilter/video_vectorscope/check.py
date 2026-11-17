"""Compare complete vectorscope output frames through the public FFmpeg CLI."""
import argparse
from array import array
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryFile


def signal(width, height, depth, hs, vs, planes, frames):
    limit = (1 << depth) - 1
    data = array("B" if depth == 8 else "H")
    for f in range(frames):
        for p in range(planes):
            w = (width + (1 << hs) - 1) >> hs if p in (1, 2) else width
            h = (height + (1 << vs) - 1) >> vs if p in (1, 2) else height
            for y in range(h):
                for x in range(w):
                    levels = (0, limit, limit // 2, (19 * x + 37 * y + 97 * p + 173 * f) & limit)
                    data.append(levels[(x + y + p + f) % 4])
    if depth > 8 and sys.byteorder == "big":
        data.byteswap()
    return data.tobytes()


def compare(stock, selected, incoming, output, graph, raw, width=31, height=19):
    args = ["-hide_banner", "-loglevel", "error", "-filter_threads", "1", "-f", "rawvideo",
            "-pixel_format", incoming, "-video_size", f"{width}x{height}", "-i", "pipe:0", "-vf", graph,
            "-pix_fmt", output, "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    with TemporaryFile() as expected, TemporaryFile() as actual:
        for binary, file in ((stock, expected), (selected, actual)):
            subprocess.run([binary, *args], input=raw, stdout=file, check=True)
            file.seek(0)
        length = 0
        while True:
            a, b = expected.read(1024 * 1024), actual.read(1024 * 1024)
            if a != b:
                first = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError((incoming, output, graph, length + first, a[first:first+8], b[first:first+8]))
            if not a:
                break
            length += len(a)
    if not length:
        raise ValueError((incoming, graph, "empty output"))
    print(json.dumps({"input": incoming, "output": output, "graph": graph, "bytes": length}), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--samples", type=Path)
    a = p.parse_args()
    for incoming, output, depth, hs, vs, planes in (
        ("yuv420p", "yuva444p", 8, 1, 1, 3), ("gbrp", "gbrp", 8, 0, 0, 3),
        ("yuv422p9le", "yuv444p9le", 9, 1, 0, 3), ("gbrap10le", "gbrap10le", 10, 0, 0, 4),
    ):
        raw = signal(31, 19, depth, hs, vs, planes, 3)
        for i, mode in enumerate(("tint", "color", "color2", "color3", "color4", "color5")):
            opts = f"m={mode}:e={i%4}:g={i%3+1}:f=7:o=0.43:i=0.51:t0=0.25:t1=-0.64:c=1"
            compare(a.stock, a.selected, incoming, output, "vflip,vectorscope=" + opts, raw)
    raw = signal(31, 19, 8, 0, 0, 4, 3)
    for x, y in ((0, 1), (2, 0), (1, 1), (0, 0)):
        compare(a.stock, a.selected, "yuva444p", "yuva444p",
                f"vectorscope=m=color2:x={x}:y={y}:l=0.1:h=0.8:g=invert:f=7", raw)
    compare(a.stock, a.selected, "yuva444p", "yuva444p",
            "sendcmd=c='0.04 vectorscope intensity 0.8',vectorscope=e=3:g=color:f=7", raw)
    compare(a.stock, a.selected, "yuv444p12le", "yuv444p12le", "vectorscope=m=color3:g=green:f=7",
            signal(31, 19, 12, 0, 0, 3, 1))
    if a.samples:
        movie = a.samples / "filter/cropdetect.mp4"
        raw = subprocess.check_output([a.stock, "-v", "error", "-i", movie, "-vf", "scale=320:180",
                                       "-frames:v", "3", "-pix_fmt", "yuv420p", "-f", "rawvideo", "-"])
        compare(a.stock, a.selected, "yuv420p", "yuva444p",
                "vectorscope=m=color4:e=3:g=color:f=7", raw, 320, 180)


if __name__ == "__main__":
    main()
