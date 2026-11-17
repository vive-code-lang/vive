"""Compare public packet sizes, payloads and diagnostics for Matroska Block lacing."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element, lace_wire, uint


def movie(track, mode, wire):
    head = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1, 1000000))
    audio = uint(0x9f, 1) + uint(0x6264, 16) + element(0xb5, struct.pack(">f", 8000))
    desc = uint(0xd7, track) + uint(0x73c5, track) + uint(0x83, 2)
    desc += element(0x86, b"A_PCM/INT/LIT") + element(0xe1, audio)
    entry = element(0xa3, block(track, 0, 0x80 | mode << 1, wire))
    return head + element(0x18538067, info + element(0x1654ae6b, element(0xae, desc)) + cluster(entry, 0))


def examples():
    for mode, sizes in ((0, (8,)), (1, (510, 8, 2)), (2, (12, 12, 12)), (3, (88, 6, 134, 4))):
        parts = [bytes((i * 37 + n) & 255 for i in range(n)) for n in sizes]
        yield f"mode-{mode}", mode, lace_wire(parts, mode) if mode else parts[0], parts, b""
    for mode in (1, 2):
        yield f"one-{mode}", mode, b"\x00abcd", [b"abcd"], b""
    # With one EBML frame the first explicit size still counts toward the total.
    yield "one-ebml", 3, b"\0\x82abcdef", [b"abcd"], b""
    parts = [b"xx"] * 256
    yield "all-256", 2, lace_wire(parts, 2), parts, b""
    yield "ones-vint", 3, b"\x01\xff" + b"x" * 127 + b"y", [b"x" * 127, b"y"], b""
    for name, mode, wire, message in (
        ("xiph-overrun", 1, b"\x01\xff\x01x", b"Error parsing frame sizes."),
        ("uneven-fixed", 2, b"\x02abcd", b"Error parsing frame sizes."),
        ("zero-vint", 3, b"\x01\0", b"invalid as first byte"),
        ("short-vint", 3, b"\x01\x20\x80", b"File ended prematurely"),
        ("negative-delta", 3, b"\x02\x81\x80abcd", b"Error parsing frame sizes."),
        ("overflow-vint", 3, b"\x01\x08\xff\xff\xff\xff", b"Error parsing frame sizes."),
    ):
        yield name, mode, wire, None, message


def observe(exe, args, data):
    result = subprocess.run([exe, "-v", "error", *args], input=data, capture_output=True)
    log = re.sub(rb"(?<= @ )0x[0-9a-fA-F]+", b"address", result.stderr)
    return result.returncode, result.stdout, log


def grade(stock, checked):
    examples_seen = {}
    common = ["-f", "matroska", "-fflags", "+noparse+nofillin", "-i", "pipe:0"]
    for name, mode, wire, parts, message in examples():
        for track in (3, 257):
            source = movie(track, mode, wire)
            for tool, args in (
                ("ffprobe", [*common, "-show_packets", "-show_entries", "packet=size,pos,pts,dts", "-of", "json"]),
                ("ffmpeg", [*common, "-map", "0:0", "-c", "copy", "-f", "data", "pipe:1"]),
            ):
                expected, actual = (observe(root / tool, args, source) for root in (stock, checked))
                assert actual == expected, (name, track, tool, expected, actual)
                status, output, log = actual
                if parts is None:
                    assert message in log, (name, log)
                elif tool == "ffprobe":
                    assert [int(row["size"]) for row in json.loads(output)["packets"]] == list(map(len, parts))
                else:
                    assert status == 0 and output == b"".join(parts), name
        examples_seen[name] = 4
    return {"comparisons": sum(examples_seen.values()), "per_case": examples_seen}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", required=True, type=Path)
    cli.add_argument("--checked", required=True, type=Path)
    cli.add_argument("--report", type=Path)
    args = cli.parse_args()
    result = json.dumps(grade(args.stock, args.checked), indent=2) + "\n"
    if args.report:
        args.report.write_text(result)
    print(result, end="")
