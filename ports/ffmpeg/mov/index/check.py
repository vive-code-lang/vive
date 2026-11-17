"""Exercise MOV chunk offsets and sync tables in a real file with reordered frames."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mov.fixtures import box, rewrite, source_planes, wide_offsets

STBL = [b"moov", b"trak", b"mdia", b"minf", b"stbl"]


def table(source, tag, change):
    modified, count = rewrite(source, [*STBL, tag], change)
    assert count == 1
    return modified


def cases(movie):
    yield "original", movie, None
    yield "wide", table(movie, b"stco", wide_offsets), None
    yield "clamped-count", table(movie, b"stco", lambda b: box(b"stco", b[:4] + b"\xff"*4 + b[8:])), None
    yield "duplicate-offsets", table(movie, b"stco", lambda b: box(b"stco", b)*2), b"Ignoring duplicated STCO atom"
    yield "duplicate-sync", table(movie, b"stss", lambda b: box(b"stss", b)*2), b"Duplicated STSS atom"
    yield "empty-sync", table(movie, b"stss", lambda b: box(b"stss", bytes(8))), None
    partial = box(b"stps", struct.pack(">IIIII", 0, 3, 2, 7, 11))
    yield "partial", table(movie, b"stss", lambda b: box(b"stss", b) + partial), None
    yield "duplicate-partial", table(movie, b"stss", lambda b: box(b"stss", b) + partial*2), b"Duplicated STPS atom"

    def impossible(b):
        offsets = bytearray(wide_offsets(b))
        offsets[16:24] = (1 << 63).to_bytes(8, "big")
        return offsets
    yield "impossible-offset", table(movie, b"stco", impossible), b"Impossible chunk_offset"


def run(tool, command):
    result = subprocess.run([tool, "-hide_banner", "-v", "warning", *command], capture_output=True)
    return result.returncode, result.stdout, re.sub(rb"(?<= @ )0x[0-9A-Fa-f]+", b"address", result.stderr)


def grade(stock, checked, encoder, work):
    work.mkdir(parents=True, exist_ok=True)
    seed = work / "source.mp4"
    subprocess.run([encoder, "-nostdin", "-hide_banner", "-v", "error", "-y", "-f", "rawvideo",
                    "-pixel_format", "yuv420p", "-video_size", "64x40", "-framerate", "25", "-i", "pipe:0",
                    "-c:v", "mpeg4", "-threads", "1", "-g", "5", "-bf", "2", "-f", "mp4", seed],
                   input=source_planes(frames=18), check=True)
    record = {}
    packets = ["-show_packets", "-show_entries", "packet=pts,dts,pos,size,flags", "-of", "json"]
    for name, wire, warning in cases(seed.read_bytes()):
        path = work / (name + ".mp4")
        path.write_bytes(wire)
        checks = (("ffprobe", [*packets, path]),
                  ("ffprobe", ["-read_intervals", "0.23%+0.21", *packets, path]),
                  ("ffmpeg", ["-nostdin", "-threads", "1", "-i", path, "-threads", "1", "-f", "framemd5", "pipe:1"]))
        for i, (tool, args) in enumerate(checks):
            expected, actual = (run(root / tool, args) for root in (stock, checked))
            assert expected == actual, (name, tool, expected, actual)
            status, output, log = actual
            if warning:
                assert warning in log, (name, log)
            if name != "impossible-offset":
                assert status == 0
                if i == 0:
                    assert len(json.loads(output)["packets"]) == 18
                elif i == 2:
                    assert sum(line.startswith(b"0,") for line in output.splitlines()) == 18
        record[name] = len(checks)
    return {"comparisons": sum(record.values()), "per_file": record}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for field in ("stock", "checked", "work"):
        cli.add_argument("--" + field, required=True, type=Path)
    cli.add_argument("--encoder", type=Path, help="Fixture FFmpeg with the MPEG-4 Part 2 encoder")
    cli.add_argument("--report", type=Path)
    args = cli.parse_args()
    result = json.dumps(grade(args.stock, args.checked, args.encoder or args.stock / "ffmpeg", args.work),
                        indent=2) + "\n"
    if args.report:
        args.report.write_text(result)
    print(result, end="")
