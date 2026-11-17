"""Compare every AVC-specific SEI message, parser state, and decoded frame to FFmpeg 8.1.1."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def extended(n):
    return bytes([255]) * (n // 255) + bytes([n % 255])


def message(kind, payload):
    return extended(kind) + extended(len(payload)) + payload


def bits(s):
    return int(s.ljust((len(s) + 7) // 8 * 8, "0") or "0", 2).to_bytes((len(s) + 7) // 8, "big")


def ue(n):
    binary = f"{n + 1:b}"
    return "0" * (len(binary) - 1) + binary


def cases():
    rng = random.Random(264)
    rows = []
    def add(name, payload, sps=7, reset=True, prefix=b"", trim=0):
        data = prefix + payload
        rows.append((name, struct.pack(">4BI", reset, sps, len(prefix), trim, len(data)) + data))
    for payload in (b"", b"\0", b"\0\0\xff", b"\xff\xff\xff", b"\xff\xff\1", b"\1\xff\xff",
                    b"\x38\xff\xe0\2", b"\1\2\x9b", b"\1\x28" + bytes(39)):
        add("truncated or empty", payload)
    for period in (0, 1, 2, 3, 200):
        for prefix in range(10):
            raw = bytes([0, period, 10, 11, 12, 13, 14, 15])[:prefix]
            add("green metadata/period", message(56, raw) + b"\x80", reset=bool(prefix % 2))
    for t in (1, 2, 0xff):
        for count in range(6):
            add("green metadata/metric", message(56, bytes([t, 4, 0xbe, 0xef])[:count]) + b"\x80")
    for r in (0, 4, 65535, 65536, 2**28):
        add("recovery point", message(6, bits(ue(r) + "1011")) + b"\x80")
    for sps in range(32):
        for id_ in (0, 1, 30, 31):
            payload = bits(ue(id_)) + rng.randbytes(25)
            add("buffering period", message(0, payload) + message(56, b"\1\5\x00\x04") + b"\x80", sps)
    for size in (0, 1, 3, 7, 37, 40, 41, 255, 267):
        add("picture payload limits", message(1, rng.randbytes(size)) + b"\x80")
    clocks = [1, 1, 1, 2, 2, 3, 3, 2, 3]
    for flags in (4, 5, 6, 7, 12, 15):
        offset_width = 31 if flags & 8 else 5
        for picture, count in enumerate(clocks):
            prefix = ("1" * (64 if flags & 8 else 8)) if flags & 3 else ""
            stream = prefix + f"{picture:04b}"
            for i in range(count):
                # Clock type, counting convention, full/partial timestamp, frame count.
                full = i % 2 == 0
                stream += "1" + f"{i:02b}0" + "00100" + str(int(full)) + "01" + "11101010"
                for value, width in ((43, 6), (9, 6), (17, 5)):
                    stream += ("" if full else "1") + f"{value:0{width}b}"
                stream += "1" * offset_width
            add("full and partial picture clocks", message(1, bits(stream)) + b"\x80", flags, False)
    # Reuse a context so absent fields and remembered drop-frame flags remain observable.
    for idx in range(2200):
        kind = rng.choice((0, 1, 1, 1, 1, 1, 6, 56, 255, 511))
        n = rng.randrange(0, 41) if kind == 1 else rng.randrange(1, 30)
        data = message(kind, rng.randbytes(n)) + b"\x80"
        add("mixed history", data, rng.randrange(32), idx % 11 == 0, bytes(range(idx % 3)), idx % 8)
    return rows


def frames(build, data):
    run = lambda tool, opts: subprocess.run([build / tool, "-v", "error", *opts], input=data,
                                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout
    pixels = run("ffmpeg", ["-threads", "1", "-f", "h264", "-i", "pipe:0", "-map", "0:v:0",
                            "-fps_mode", "passthrough", "-f", "framecrc", "pipe:1"])
    metadata = json.loads(run("ffprobe", ["-f", "h264", "-show_frames", "-of", "json", "pipe:0"]))
    return pixels, metadata


def run(stock, vive, streams):
    builds = [stock.resolve(), vive.resolve()]
    rows = cases()
    for build in builds:
        subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "probe.mk", "avc-sei-client"],
                       cwd=build, check=True)
    data = b"".join(packet for _, packet in rows)
    traces = [subprocess.run([b / "avc-sei-client"], input=data, capture_output=True, check=True).stdout.splitlines()
              for b in builds]
    if traces[0] != traces[1]:
        mismatch = next(i for i, (old, new) in enumerate(zip(*traces)) if old != new)
        raise ValueError(f"state differs at row {mismatch}, {rows[mismatch-144][0] if mismatch >= 144 else 'stereo'}")
    assert all(len(t) == 144 + len(rows) for t in traces)
    counts = Counter(row.split(None, 1)[0].decode() for row in traces[0][144:])
    decoded = {}
    for path in streams:
        original = path.read_bytes()
        # Insert recovery, green metadata, and user data immediately before a slice.
        at = next(m.start() for m in re.finditer(rb"\x00\x00(?:\x00)?\x01(.)", original, re.DOTALL)
                  if m[1][0] & 31 in (1, 5))
        body = message(6, b"\x84") + message(56, b"\x01\x05\x12\x34") + message(5, bytes(range(16)) + b"Surface SEI") + b"\x80"
        escaped = re.sub(rb"(\x00\x00)(?=[\x00-\x03])", lambda m: m[1] + b"\x03", body)
        for label, stream in (("original", original), ("injected", original[:at] + b"\x00\x00\x01\x06" + escaped + original[at:])):
            a, b = (frames(build, stream) for build in builds)
            if a != b or not a[1]["frames"]:
                raise ValueError(f"decoded output differs or is empty for {path.name}/{label}")
            if label == "injected" and not any("user data unregistered" in sd.get("side_data_type", "").lower()
                    for row in a[1]["frames"] for sd in row.get("side_data_list", [])):
                raise ValueError(f"missing unregistered SEI side data for {path}")
            decoded[f"{path.name}/{label}"] = len(a[1]["frames"])
    return dict(stereo_modes=144, sei_context_transitions=len(rows), return_codes=counts, decoded_frames=decoded)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("streams", nargs="*", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.stock, args.vive, args.streams), sort_keys=True))
