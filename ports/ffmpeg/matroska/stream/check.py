"""Compare Matroska discovery, packet delivery, recovery and EOF over files and pipes."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element
from matroska.lacing.check import movie, observe


def inputs():
    first = bytes(range(16))
    second = bytes(reversed(first))
    base = movie(3, 0, first)
    segment = bytes.fromhex("18538067")
    id_offset = base.index(segment)
    size_offset = id_offset + len(segment)
    body = base[size_offset+9-base[size_offset].bit_length():]
    meta = body[:body.index(bytes.fromhex("1f43b675"))]
    prefix = base[:id_offset]

    def packet(track, time, payload, flags=0x80):
        return element(0xa3, block(track, time, flags, payload))

    a = cluster(packet(3, 0, first), 0)
    b = cluster(packet(3, 3, second), 100)
    def wrap(parts, unknown=False):
        return prefix + element(0x18538067, meta + parts, unknown=unknown)

    yield "empty", wrap(b""), None
    yield "two-clusters", wrap(a+b), 2
    yield "unknown-cluster", wrap(cluster(packet(3, 0, first), 0, unknown=True)+b, True), 2
    yield "unknown-parent", wrap(a+b, True), 2
    yield "bad-track", wrap(cluster(packet(19, 0, second), 0)+a+b), None
    yield "short-block", wrap(cluster(element(0xa3, b"\x83\0"), 0)+a+b), None
    yield "short-laces", wrap(cluster(packet(3, 0, b"\x01\xff", 0x82), 0)+a+b), None
    group = element(0xa1, block(3, 0, 0, first)) + element(0x9b, b"\x05")
    yield "block-groups", wrap(cluster(element(0xa0, group) + element(0xa0, group + element(0xfb, b"\xff")), 0)), 2
    yield "trailing-byte", wrap(a) + b"Q", None
    yield "trailing-garbage", wrap(a) + b"QZ", None
    yield "damaged-cluster", wrap(a+b[:-5], True), None
    yield "resync", wrap(a+b"\0bad"+b, True), None


def grade(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    records = {}
    for case, wire, count in inputs():
        path = work / (case + ".mkv")
        path.write_bytes(wire)
        for transport, src, data in (("file", path, None), ("pipe", "pipe:0", wire)):
            commands = (("ffprobe", ["-loglevel", "warning", "-f", "matroska", "-show_packets", "-show_streams",
                                     "-show_data", "-of", "json", src]),
                        ("ffmpeg", ["-nostdin", "-f", "matroska", "-i", src, "-map", "0:a", "-c", "copy",
                                    "-f", "data", "pipe:1"]))
            for tool, args in commands:
                native, surface = (observe(arm / tool, args, data) for arm in (stock, checked))
                assert native == surface, (case, transport, tool, native, surface)
                rc, body, log = native
                if tool == "ffprobe" and count is not None:
                    assert rc == 0 and len(json.loads(body)["packets"]) == count, (case, transport, log)
                if tool == "ffmpeg" and count is not None:
                    assert rc == 0 and len(body) == count * 16
                records[f"{case}-{transport}-{tool}"] = rc
    return {"comparisons":len(records), "exit_codes":records}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "work", "report"):
        cli.add_argument("--" + key, type=Path, required=True)
    a = cli.parse_args()
    result = grade(a.stock, a.checked, a.work)
    a.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["comparisons"], "public stream reads and copies")
