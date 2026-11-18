"""Compare registered video filters on the first three frames of a real clip."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryFile


def decoded(exe, clip, fmt):
    command = [exe, "-v", "error", "-threads", "1", "-i", clip, "-an", "-frames:v", "3",
               "-vf", "scale=96:64", "-pix_fmt", fmt, "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    return subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout


def render(exe, args, data):
    # Seekable input and diagnostics keep FFmpeg's error path independent of
    # pipe capacity when a configuration fails before consuming the pictures.
    with TemporaryFile() as stream, TemporaryFile() as log:
        stream.write(data)
        stream.seek(0)
        result = subprocess.run([exe, *args], stdin=stream, stdout=subprocess.PIPE, stderr=log)
        log.seek(0)
        result.stderr = log.read()
        return result


def check(stock, selected, decode, clip, report, cases):
    media = {}
    records = []
    for fmt, graph, mux, valid in cases():
        if fmt not in media:
            media[fmt] = decoded(decode, clip, fmt)
        graphs = graph if isinstance(graph,tuple) else (graph,graph)
        args = ["-nostdin", "-v", "error", "-threads", "1", "-filter_threads", "3", "-f", "rawvideo", "-pixel_format", fmt,
                "-video_size", "96x64", "-framerate", "25", "-i", "pipe:0",
                "-pix_fmt", fmt, "-c:v", "rawvideo", "-threads:v", "1", "-f", mux, "pipe:1"]
        a, b = (render(exe, [*args[:-1], "-vf", g, args[-1]], media[fmt])
                for exe,g in zip((stock,selected),graphs))
        record = dict(format=fmt, filter=graph, mux=mux, stock=a.returncode, selected=b.returncode,
                      matched=a.stdout == b.stdout, output_bytes=len(a.stdout))
        records.append(record)
        if (a.returncode != b.returncode or (a.returncode == 0) != valid or a.stdout != b.stdout
                or (valid and not a.stdout) or (not valid and a.stdout)):
            pos = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y), None)
            if report:
                report.write_text(json.dumps(records, indent=2) + "\n")
            raise ValueError(f"{record}, first different byte {pos}, stock {a.stderr[-350:]!r}, selected {b.stderr[-350:]!r}")
    if report:
        report.write_text(json.dumps(records, indent=2) + "\n")
    print(f"{sum(c[3] for c in cases())} matching raw video/framecrc streams and "
          f"{sum(not c[3] for c in cases())} matching refusals from {clip.name}")


def main(cases, description):
    ap = argparse.ArgumentParser(description=description)
    ap.add_argument("stock", type=Path)
    ap.add_argument("selected", type=Path)
    ap.add_argument("clip", type=Path)
    ap.add_argument("--decode", type=Path, help="full stock FFmpeg used only to decode the source pictures")
    ap.add_argument("--report", type=Path)
    opts = ap.parse_args()
    check(opts.stock, opts.selected, opts.decode or opts.stock, opts.clip, opts.report, cases)
