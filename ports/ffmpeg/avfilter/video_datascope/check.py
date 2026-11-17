"""Compare registered scope frames from two public FFmpeg binaries."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def samples(size):
    return bytes((i * 29 + (i >> 6) * 117 + ((i >> 10) ^ (i >> 4))) & 255 for i in range(size))


def capture(binary, pixel_format, frame, width, height, filtergraph, threads):
    command = [binary, "-hide_banner", "-loglevel", "error", "-filter_threads", str(threads),
               "-f", "rawvideo", "-pixel_format", pixel_format, "-video_size", f"{width}x{height}",
               "-i", "pipe:0", "-vf", filtergraph, "-pix_fmt", pixel_format, "-c:v", "rawvideo",
               "-threads", "1", "-f", "rawvideo", "pipe:1"]
    return subprocess.run(command, input=frame, capture_output=True)


def cases():
    for fmt, multiplier, divisor in (("yuv420p", 3, 2), ("yuv444p10le", 6, 1),
                                     ("gray", 1, 1), ("rgb24", 3, 1), ("rgba64le", 8, 1)):
        width, height = 80, 48
        frame = samples(width * height * multiplier // divisor * 2)
        for mode in ("mono", "color", "color2"):
            for axis, display, components in ((0, "hex", 15), (1, "dec", 5)):
                graph = f"vflip,datascope=s=320x220:mode={mode}:axis={axis}:format={display}:components={components}:x=3:y=2"
                yield fmt, frame, width, height, graph, 3
        yield fmt, frame, width, height, "datascope=s=96x64:axis=1:components=8:x=82:y=47", 1
    fmt, width, height = "yuv420p", 640, 480
    frame = samples(width * height * 3 // 2)
    yield fmt, frame, width, height, "pixscope", 1
    yield fmt, frame, width, height, "oscilloscope", 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    args = p.parse_args()
    for fmt, frame, w, h, graph, threads in cases():
        a, b = (capture(bin, fmt, frame, w, h, graph, threads) for bin in (args.stock, args.selected))
        if a.returncode or b.returncode or not a.stdout or a.stdout != b.stdout:
            offset = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y), None)
            raise RuntimeError((fmt, graph, a.returncode, a.stderr, b.returncode, b.stderr,
                                len(a.stdout), len(b.stdout), offset))
        print(json.dumps({"format": fmt, "filter": graph, "bytes": len(b.stdout),
                          "sha256": hashlib.sha256(b.stdout).hexdigest()}), flush=True)


if __name__ == "__main__":
    main()
