"""Compare complete encoded streams across FFmpeg's native motion-search modes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess


def clip():
    width, height = 112, 80
    frames = []
    for i in range(14):
        planes = []
        for p in range(3):
            w, h = (width, height) if p == 0 else (width // 2, height // 2)
            data = bytearray()
            for y in range(h):
                for x in range(w):
                    if i < 2:
                        value = 96 + 16*p
                    else:
                        t = (i // 2) % 5
                        xx, yy = (x + 3*t + 5*p) % w, (y - 2*t) % h
                        value = (11*xx + 43*yy + ((xx*yy) >> 1)) ^ (67*((xx//12 + yy//9) % 2))
                    data.append(value & 255)
            planes.append(data)
        frames.append(b''.join(planes))
    return b''.join(frames)


def configurations():
    modes = (-64, -7, -2, -1, 0, 1, 2, 5, 256, 257, 260, 263, 513, 516, 519, 769, 780, 1025, 1032)
    cases = {f"mpeg4-dia-{d}": ("mpeg4", "m4v", ["-dia_size", str(d), "-flags", "+mv4+qpel",
                                                    "-bf", "2", "-mbd", "2"]) for d in modes}
    cases.update({
        "pre-history": ("mpeg4", "m4v", ["-mepre", "2", "-pre_dia_size", "-3", "-precmp", "sse",
                                         "-last_pred", "2", "-cmp", "satd", "-subcmp", "sse"]),
        "h261-limits": ("h261", "h261", ["-s", "176x144", "-me_range", "16"]),
        "h263p-obmc": ("h263p", "avi", ["-flags", "+mv4", "-obmc", "1"]),
        "field-mpeg2": ("mpeg2video", "mpeg2video", ["-flags", "+ilme+ildct", "-bf", "2", "-dia_size", "4"]),
        "mismatch-scores": ("mpeg1video", "mpeg1video", ["-cmp", "sad", "-subcmp", "sse", "-bf", "2"]),
        "snow": ("snow", "nut", ["-strict", "-2"]),
    })

    return cases


def arguments(codec, muxer, options):
    return ["-v", "error", "-f", "rawvideo", "-pixel_format", "yuv420p", "-video_size", "112x80",
            "-framerate", "25", "-i", "pipe:0", "-fflags", "+bitexact", "-flags", "+bitexact",
            "-threads", "1", "-c:v", codec, "-q:v", "5", *options, "-f", muxer, "pipe:1"]


def check(stock, checked):
    source = clip()
    cases = configurations()

    def one(item):
        name, (codec, muxer, options) = item
        args = arguments(codec, muxer, options)
        expected = subprocess.run([stock, *args], input=source, stdout=subprocess.PIPE, check=True).stdout
        actual = subprocess.run([checked, *args], input=source, stdout=subprocess.PIPE, check=True).stdout
        if expected != actual or not actual:
            at = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b), min(len(expected), len(actual)))
            raise ValueError(f"{name}: first difference at {at}, lengths {len(expected)} and {len(actual)}")
        return name, len(actual)

    with ThreadPoolExecutor() as executor:
        return dict(executor.map(one, cases.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.checked.resolve()), indent=2))
