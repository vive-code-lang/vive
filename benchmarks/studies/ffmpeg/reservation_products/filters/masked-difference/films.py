#!/usr/bin/env python3
"""Verify each complete filtered film over a named file and stdin."""
import argparse
from array import array
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
from urllib.request import urlretrieve

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from frames import CACHE, program, save

FATE = "https://fate-suite.ffmpeg.org/r210/r210.avi"
WIDTH, HEIGHT = 640, 480


def picture_words(data):
    values = array("H")
    values.frombytes(data)
    if sys.byteorder == "big":
        values.byteswap()
    return values


def wire(values):
    if sys.byteorder == "big":
        values.byteswap()
    return values.tobytes()


def real_inputs(stock, movie, directory):
    raw = subprocess.check_output([stock, "-nostdin", "-v", "error", "-threads", "1", "-filter_threads", "1",
        "-i", movie, "-vf", "format=gbrp10le", "-frames:v", "3", "-threads", "1", "-c:v", "rawvideo",
        "-pix_fmt", "gbrp10le", "-f", "rawvideo", "-"])
    pictures = picture_words(raw)
    horizontal, vertical = array("H"), array("H")
    plane = WIDTH * HEIGHT
    for start in range(0, len(pictures), plane):
        for y in range(HEIGHT):
            left = start + y * WIDTH
            bottom = start + (HEIGHT - y - 1) * WIDTH
            horizontal.extend(pictures[left:left + WIDTH][::-1])
            vertical.extend(pictures[bottom:bottom + WIDTH])
    paths = [movie, directory/"horizontal.gbrp10le", directory/"vertical.gbrp10le"]
    paths[1].write_bytes(wire(array("H", horizontal)))
    paths[2].write_bytes(wire(array("H", vertical)))
    return paths, (pictures, horizontal, vertical)


def real_output(kind, row, inputs):
    plane = WIDTH * HEIGHT
    out = array("H")
    for frame in range(3):
        for p in range(3):
            samples = []
            for i, indices in enumerate(row["source_frames"]):
                start = (indices[frame] * 3 + p) * plane
                samples.append(inputs[i][start:start + plane])
            if p == 1:  # Both original graphs select planes 0 and 2.
                out.extend(samples[0 if kind == "clamp" else 1])
            elif kind == "clamp":
                out.extend(min(max(s, lo - 27), min(1023, hi + 113)) for s, lo, hi in zip(*samples))
            elif row["mode"] == 0:
                out.extend(s if abs(s-r) <= row["cutoff"] else r for s, r in zip(*samples))
            else:
                out.extend(min(s, max(0, r-row["cutoff"])) for s, r in zip(*samples))
    return wire(out)


def execute(app, kind, row, paths, name, route):
    movie = name.startswith("r210-")
    fmt = row.get("codec", row.get("format"))
    argv = [app, "-nostdin", "-v", "error", "-filter_complex_threads", "1" if route == "file" else "3"]
    if kind == "threshold":
        rate = name.split("-")[1].replace("_", "/") if movie else "25"
    else:
        rate = "30000/1001" if name.endswith("-matched") else "25"
    for i, src in enumerate(paths):
        if i or not movie:
            argv += ["-f", "rawvideo", "-framerate", rate, "-pixel_format", fmt, "-video_size",
                     "640x480" if movie else "11x7"]
        argv += ["-threads", "1", "-i", "pipe:0" if route == "pipe" and i == 0 else src]
    argv += ["-filter_complex", row["graph"], "-map", "[out]", "-threads", "1", "-frames:v", "3",
             "-c:v", "rawvideo", "-pix_fmt", fmt, "-f", "rawvideo", "-"]
    return subprocess.check_output(argv, input=paths[0].read_bytes() if route == "pipe" else None, timeout=90)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("filter", choices=("clamp", "threshold"))
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--origin", action="append", choices=("git", "official"))
    parser.add_argument("--arm", action="append")
    parser.add_argument("--case", action="append")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--r210", type=Path, help="original FATE r210/r210.avi for the full corpus")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    kind = args.filter
    corpus = json.loads((HERE/"source/films.json").read_text())[kind]
    names = args.case or (list(corpus) if args.full else
            ["gray-maskedclamp-all", "gray16le-maskedclamp-rest"] if kind == "clamp" else ["gray-difference", "gray16le-absolute"])
    origins = args.origin or (["git", "official"] if args.full else ["git"])
    arms = args.arm or (["clamp-checked"] if kind == "clamp" else ["saturated"])
    results = []
    with tempfile.TemporaryDirectory(prefix="vive-masked-films-") as temporary:
        work = Path(temporary)
        with tarfile.open(HERE/"source/film-fixtures.tar.xz") as archive:
            archive.extractall(work, filter="data")
        movie = args.r210 or args.cache/"historical/samples/r210/r210.avi"
        real = any(name.startswith("r210-") for name in names)
        if real and not movie.is_file():
            movie.parent.mkdir(parents=True, exist_ok=True)
            urlretrieve(FATE, movie)
        pictures = real_inputs(program(args.cache, origins[0], "clamp-stock" if kind == "clamp" else "stock", "ffmpeg"), movie, work) if real else None
        for name in names:
            row = corpus[name]
            if name.startswith("r210-"):
                paths = pictures[0][:3 if kind == "clamp" else 2]
                gold = real_output(kind, row, pictures[1])
            else:
                fmt = row.get("codec", row.get("format"))
                paths = [work/kind/(fmt + f"-{i}.input") for i in range(3 if kind == "clamp" else 2)]
                gold = (work/kind/(name + "-checked.raw")).read_bytes()
            for origin in origins:
                for arm in arms:
                    app = program(args.cache, origin, arm, "ffmpeg")
                    for route in ("file", "pipe"):
                        output = execute(app, kind, row, paths, name, route)
                        if output != gold:
                            mismatch = next((i for i, (a, b) in enumerate(zip(output, gold)) if a != b), None)
                            raise ValueError((origin, arm, name, route, len(output), len(gold), mismatch))
                        results.append({"origin": origin, "arm": arm, "case": name, "route": route, "bytes": len(gold)})
    save({"filter": kind, "films": len(names), "processes": len(results),
          "compared_bytes": sum(row["bytes"] for row in results), "rows": results}, args.out)
    print(f"{kind}: {len(names)} films, {len(results)} complete process outputs")


if __name__ == "__main__":
    main()
