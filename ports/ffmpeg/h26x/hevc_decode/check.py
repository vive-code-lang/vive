"""Compare registered HEVC packet submission, receive, metadata and drain with stock."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def record(payload, extra=b"", profile=0):
    return struct.pack(">III", len(payload), len(extra), profile) + payload + extra


def nal(kind, body=b"\x80", layer=0, temporal=0):
    return b"\0\0\1" + bytes([(kind << 1) | (layer >> 5), (layer & 31) << 3 | (temporal + 1)]) + body


def packets(probe, clip):
    stream = clip.read_bytes()
    data = json.loads(subprocess.check_output([probe, "-v", "error", "-f", "hevc", "-show_packets",
                       "-show_entries", "packet=pos,size", "-of", "json", clip]))
    return [stream[int(p["pos"]):int(p["pos"]) + int(p["size"])] for p in data["packets"]]


def cases(units):
    first, *rest = units[:12]
    normal = b"".join(map(record, [first, *rest]))
    starts = list(re.finditer(rb"\x00\x00(?:\x00)?\x01", first))
    extra = b"".join(first[m.start():starts[i + 1].start() if i + 1 < len(starts) else len(first)]
                     for i, m in enumerate(starts) if first[m.end()] >> 1 & 63 in (32, 33, 34))
    dovi = nal(62, b"\x19\0\0\3\2\x80")
    yield "normal", normal
    yield "drain and reuse", normal + struct.pack(">III", 0xffffffff, 0, 0) + normal
    yield "packet metadata", record(first, extra, 5) + record(b"".join(rest[:1]), profile=1) + record(first, profile=8)
    yield "damaged extradata", record(first, b"\1") + normal
    yield "NAL admission", (record(nal(36) + nal(37) + first + nal(41) + nal(36)) +
                            record(first + first) + record(nal(0, b"\xff\xff")) + normal)
    yield "Dolby Vision", (record(first + dovi) + record(nal(36) + dovi) +
                          record(first + nal(62, layer=1)) + record(first + nal(62, temporal=1)))


def trace(build, mode, data):
    run = subprocess.run([build / "hevc-decode-client", *map(str, mode)],
                         input=data, capture_output=True, check=True)
    # Frame workers can log concurrently with a caller's receive loop.
    logs = re.sub(rb" @ 0x[\da-fA-F]+", b"", run.stderr).splitlines()
    return run.stdout, sorted(logs)


def leading_terminators(stock, checked, clip, units):
    prefix = re.compile(rb"^\x00\x00+(?:\x01)(.)", re.DOTALL)
    def starts_sequence(packet):
        first = prefix.match(packet)
        return first and (first[1][0] >> 1 & 63) in (36, 37)
    if not any(map(starts_sequence, units)):
        return []
    delimiter = nal(35, b"\x50")
    original = b"".join(map(record, units))
    marked = b"".join(record((delimiter if starts_sequence(p) else b"") + p) for p in units)
    rows = []
    for threads in (1, 3):
        mode = (0, 0, threads, 0)
        expected = trace(stock, mode, original)
        actual = trace(checked, mode, marked)
        if actual != expected:
            raise ValueError(f"{clip.name}: AUD changed sequence transition with {threads} workers")
        rows.append(dict(stream=clip.name, case="leading sequence terminator after AUD", mode=mode,
                         frames=sum(line.startswith(b"F ") for line in actual[0].splitlines()),
                         diagnostics=len(actual[1])))
    return rows


def check(stock, checked, clips):
    for build in (stock, checked):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-decode-client"],
                       cwd=build, stdout=sys.stderr, check=True)
    rows = []
    for clip in clips:
        units = packets(stock / "ffprobe", clip)
        rows.extend(leading_terminators(stock, checked, clip, units))
        for name, data in cases(units):
            modes = [(-16, 0, 1, 0), (0, 1, 1, 1), (0, 0, 3, 0)]
            if name == "normal":
                modes += [(level, 0, 1, 0) for level in (8, 16, 24, 32, 48)]
            for mode in modes:
                a, b = [trace(build, mode, data) for build in (stock, checked)]
                if a != b:
                    raise ValueError(f"{clip.name} {name} {mode}: stock {a[0][-250:]!r}/{a[1][-3:]}, "
                                     f"Surface {b[0][-250:]!r}/{b[1][-3:]}")
                rows.append(dict(stream=clip.name, case=name, mode=mode,
                                 frames=sum(line.startswith(b"F ") for line in a[0].splitlines()),
                                 diagnostics=len(a[1])))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("clips", type=Path, nargs="+")
    args = parser.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.checked.resolve(), args.clips), indent=2))
