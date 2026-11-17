"""Compare MOV sample clocks, random access and dependency flags through the public demuxer."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mov.fixtures import box, boxes, relocate_chunks, rewrite, source_planes
from upstream.registered_client import link_client

STBL = [b"moov", b"trak", b"mdia", b"minf", b"stbl"]


def movies(original):
    def edits(changes):
        def sample_table(body):
            entries = {tag: body[start:end] for tag, _, start, end in boxes(body, 0, len(body))}
            for tag, change in changes.items():
                entries[tag] = change(entries.get(tag, b""))
            return box(b"stbl", b"".join(box(tag, data) for tag, data in entries.items()))
        changed, tracks = rewrite(original, STBL, sample_table)
        return relocate_chunks(changed, len(changed) - len(original), tracks)

    def rows(entries, version=0):
        return struct.pack(">II", version << 24, len(entries)) + b"".join(struct.pack(">II", a, b) for a, b in entries)

    def change_offset(body, index, offset):
        parts = list(struct.iter_unpack(">II", body[8:]))
        parts[index] = (parts[index][0], offset)
        return rows(parts, 1)

    yield "reordered", original, ()
    for name, durations in (("negative-delta", [(8, 1001), (1, 0xfffffffe), (10, 1001)]),
                            ("clipped-delta", [(1, 0x7fffffff), (18, 1001)]),
                            ("zero-delta", [(19, 0)])):
        yield name, edits({b"stts": lambda _, r=durations: rows(r)}), ("-max_stts_delta", "2000")
    for name, index, offset in (("early-offset", 2, 0xffffc180), ("terminal-offset", -1, 0xffffc180),
                                ("clamped-offset", 2, 0x80000000)):
        yield name, edits({b"ctts": lambda b, i=index, v=offset: change_offset(b, i, v)}), ()
    clipped = [(0, 0x80000000), (0xffffffff, 4), (1, 0), (18, 0xfffffff9)]
    yield "ignored-runs", edits({b"ctts": lambda _: rows(clipped, 1)}), ()
    sync = {b"stss": lambda _: struct.pack(">III", 0, 1, 1),
            b"stps": lambda _: struct.pack(">IIII", 0, 2, 7, 14)}
    yield "partial-sync", edits(sync), ()
    yield "random-access-group", edits({**sync,
        b"sgpd": lambda _: struct.pack(">I4sII", 1 << 24, b"rap ", 1, 1) + b"\x80",
        b"sbgp": lambda _: struct.pack(">I4sI", 0, b"rap ", 4) +
                            b"".join(struct.pack(">II", n, i) for n, i in [(5, 0), (2, 1), (8, 0), (4, 1)])}), ()
    yield "sample-dependencies", edits({b"sdtp": lambda _: bytes(4) + bytes([0x28, 0x10, 0x20] * 6 + [0x28])}), ()


def run(tool, arguments, data=None):
    proc = subprocess.run([tool, "-v", "warning", *arguments], input=data, capture_output=True)
    return proc.returncode, proc.stdout, re.sub(rb"(?<= @ )0x[0-9a-fA-F]+", b"address", proc.stderr)


def grade(stock, checked, encoder, work):
    work.mkdir(parents=True, exist_ok=True)
    seed = work / "source.mp4"
    subprocess.run([encoder, "-v", "error", "-y", "-f", "rawvideo", "-pixel_format", "yuv420p",
                    "-video_size", "64x40", "-framerate", "24000/1001", "-i", "pipe:0", "-c:v", "mpeg4",
                    "-threads", "1", "-g", "8", "-bf", "2", "-video_track_timescale", "24000",
                    "-movflags", "+faststart+negative_cts_offsets", seed], input=source_planes(), check=True)
    clients = [link_client(arm, Path(__file__).with_name("packet_flags.c"), work / (arm.name + "-flags"))
               for arm in (stock, checked)]
    records = {}
    flags = {}
    observed = {}
    packet_fields = ["-show_packets", "-show_streams", "-show_data", "-of", "json"]
    for label, wire, options in movies(seed.read_bytes()):
        path = work / (label + ".mp4")
        path.write_bytes(wire)
        commands = (("ffprobe", [*options, *packet_fields, path], None),
                    ("ffprobe", [*options, *packet_fields, "pipe:0"], wire),
                    ("ffprobe", [*options, "-read_intervals", "0.26%+0.28", *packet_fields, path], None),
                    ("ffmpeg", [*options, "-nostdin", "-i", path, "-map", "0:v", "-threads", "1",
                                "-fps_mode", "passthrough", "-f", "framemd5", "pipe:1"], None))
        for index, (tool, args, payload) in enumerate(commands):
            original, actual = (run(arm / tool, args, payload) for arm in (stock, checked))
            assert original == actual, (label, tool, original[0], actual[0], original[2], actual[2])
            assert original[0] == 0, (label, tool, original[2])
            if index == 0:
                packets = json.loads(original[1])["packets"]
                observed[label] = [(p.get("dts"), p.get("pts"), p["flags"]) for p in packets]
                records[label] = {"packets": len(packets), "public_commands": len(commands)}
        if label in ("reordered", "sample-dependencies"):
            outputs = [subprocess.check_output([client, path]) for client in clients]
            assert outputs[0] == outputs[1]
            flags[label] = [int(row) for row in outputs[0].splitlines()]
            records[label]["public_commands"] += 1
    assert flags["sample-dependencies"] != flags["reordered"]
    for changed in ("clipped-delta", "early-offset", "random-access-group"):
        assert observed["reordered"] != observed[changed], changed
    return {"comparisons": sum(v["public_commands"] for v in records.values()), "movies": records}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "work", "report"):
        cli.add_argument("--" + name, type=Path, required=True)
    cli.add_argument("--encoder", type=Path, help="FFmpeg with the MPEG-4 Part 2 encoder")
    args = cli.parse_args()
    report = grade(args.stock, args.checked, args.encoder or args.stock / "ffmpeg", args.work)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(report["comparisons"], "file, pipe, interval and decoded-frame comparisons")
