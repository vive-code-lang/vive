"""Replay the byte-window command matrix or generate its raster inputs."""

import argparse
import csv
import json
from pathlib import Path
import random
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace


def matrices(check, stock, fate):
    cases = []
    for width, height, color, adam in ((31, 17, 2, 0), (641, 359, 6, 1),
                                       (1024, 768, 6, 0), (512, 384, 2, 1)):
        data, _, pixels, _ = check.png(width, height, color, 8, adam, 2, seed=53)
        if color == 2:
            pixels = b"".join(pixels[i:i+3] + b"\xff" for i in range(0, len(pixels), 3))
        cases.append(check.Vector(f"{width}x{height}-color{color}-adam{adam}", data, pixels, width, height))
    data = (fate / "png/01.png").read_bytes()
    width, height = struct.unpack_from(">II", data, 16)
    decoded = check.decode(stock, True, data)
    assert decoded.returncode == 0 and len(decoded.stdout) == width * height * 4
    cases.insert(1, check.Vector("fate-lavf-png-01", data, decoded.stdout, width, height))
    return cases


def command_matrix(check, options):
    names = ("stock", "published", "current", "offset", "window")
    programs = {name: getattr(options, name).resolve() for name in names}
    for name in ("current", "offset", "window"):
        args = SimpleNamespace(reference=programs["stock"], cli=programs[name],
                               fate_images=options.fate, samples=None)
        with tempfile.TemporaryDirectory() as tmp:
            report = check.suite(args, Path(tmp), None)
        (options.out / (name + "-suite.json")).write_text(json.dumps(report, indent=2) + "\n")
    cases = matrices(check, programs["stock"], options.fate)
    for case in cases:
        (options.out / (case.name + ".png")).write_bytes(case.data)
        for name, exe in programs.items():
            check.expected_output(exe, name == "stock", case)
    rng = random.Random(20261026)
    with (options.out / "cli.tsv").open("w", newline="") as stream:
        rows = csv.writer(stream, delimiter="\t")
        rows.writerow(("case", "block", "order", "variant", "ns"))
        for block in range(options.blocks):
            ordered = cases.copy()
            rng.shuffle(ordered)
            for case in ordered:
                exe_order = list(programs)
                rng.shuffle(exe_order)
                for rank, name in enumerate(exe_order):
                    command = check.output_args(programs[name], name == "stock",
                                                options.out / (case.name + ".png"), "-")
                    start = time.perf_counter_ns()
                    run = subprocess.run(command, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
                    elapsed = time.perf_counter_ns() - start
                    assert run.returncode == 0, run.stderr
                    rows.writerow((case.name, block, rank, name, elapsed))


def raster_inputs(check, out):
    for width, height in ((1, 9), (8, 1), (3, 2), (64, 48), (512, 384)):
        for channels, color in ((3, 2), (4, 6)):
            pixels = check.planes(width, height, color, 8, 23)
            rgba = bytes(v for row in pixels for pixel in row
                         for v in (pixel if channels == 4 else (*pixel, 255)))
            for adam in (0, 1):
                name = f"{width}x{height}-{channels}-{adam}"
                data, _ = check.scanlines(pixels, color, 8, adam, 2)
                (out / (name + ".raw")).write_bytes(data)
                (out / (name + ".rgba")).write_bytes(rgba)


def summarize(path):
    rows = {}
    for row in csv.DictReader(path.open(), delimiter="\t"):
        rows.setdefault(row["case"], {}).setdefault(row["block"], {})[row["variant"]] = int(row["ns"])
    for case, blocks in rows.items():
        for left, right in (("window", "current"), ("window", "offset"), ("window", "stock")):
            ratios = [block[left] / block[right] for block in blocks.values()]
            q1, _, q3 = statistics.quantiles(ratios, n=4)
            print(f"{case}\t{left}/{right}\t{statistics.median(ratios):.3f}\t{q1:.3f}\t{q3:.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    summarize_cmd = commands.add_parser("summary")
    summarize_cmd.add_argument("tsv", type=Path)
    for cmd in ("raster-inputs", "cli"):
        child = commands.add_parser(cmd)
        child.add_argument("--root", type=Path, required=True, help="Vive source checkout with PNG correctness fixtures")
        child.add_argument("--out", type=Path, required=True)
        if cmd == "cli":
            for name in ("stock", "published", "current", "offset", "window", "fate"):
                child.add_argument("--" + name, type=Path, required=True)
            child.add_argument("--blocks", type=int, default=24)
    options = parser.parse_args()
    if options.command == "summary":
        summarize(options.tsv)
        return
    sys.path.insert(0, str(options.root.resolve() / "ports/ffmpeg"))
    import png_file_check as check
    options.out.mkdir(parents=True, exist_ok=True)
    if options.command == "raster-inputs":
        raster_inputs(check, options.out)
    else:
        command_matrix(check, options)


if __name__ == "__main__":
    main()
