"""Compare FFmpeg audio frame descriptions and check each Adler sum from the source PCM."""
import argparse
from pathlib import Path
import tempfile
import re
import struct
import subprocess
import zlib

from upstream.api_client import build_test_client


FORMATS = {"u8": ("B", "u8"), "s16le": ("h", "s16"), "s32le": ("i", "s32"),
           "s64le": ("q", "s64"), "f32le": ("f", "flt"), "f64le": ("d", "dbl")}
HEADER = re.compile(rb"n:\d+ pts:.*?plane_checksums: \[ [^\]]+\]")
SUMS = re.compile(rb"checksum:([0-9A-F]{8}) plane_checksums: \[ (.*?)\s*\]")


def render(exe, transport, label, layout, size, data):
    graph = f"aresample=osf={label},asetnsamples=n={size}:p=0,ashowinfo"
    args = [exe, "-hide_banner", "-nostdin", "-nostats", "-v", "info", "-filter_threads", "1",
            "-f", transport, "-ar", "48000", "-ch_layout", layout, "-i", "pipe:0", "-af", graph,
            "-c:a", "pcm_" + transport, "-f", transport, "pipe:1"]
    result = subprocess.run(args, input=b"".join(data), capture_output=True)
    if result.returncode or result.stdout != b"".join(data):
        raise ValueError(f"{exe} {label}/{layout}: PCM or status {result.returncode}: {result.stderr!r}")
    return HEADER.findall(result.stderr)


def check(stock, selected):
    observed = 0
    for fmt, (code, sample_format) in FORMATS.items():
        width = struct.calcsize(code)
        for planar in (False, True):
            channels, layout, size, length = (16, "hexadecagonal", 13, 49) if planar else (2, "stereo", 1801, 1909)
            # FFmpeg has an S64 sample format and no raw S64 demuxer. Converting
            # signed 32-bit PCM into S64 shifts its samples left by 32 bits.
            transport = "s32le" if code == "q" else fmt
            label = sample_format + ("p" if planar else "")
            encoded = []
            rows = []
            for i in range(length):
                values = [((i + 11) * (ch + 7) % 201) - 100 for ch in range(channels)]
                values = [v / 128 if code in "fd" else v + 100 if code == "B" else v for v in values]
                encoded.append(struct.pack("<" + FORMATS[transport][0] * channels, *values))
                rows.append(struct.pack("<" + code * channels, *([v << 32 for v in values] if code == "q" else values)))
            expected = []
            for start in range(0, len(rows), size):
                chunk = rows[start:start + size]
                planes = ([b"".join(r[ch * width:(ch + 1) * width] for r in chunk) for ch in range(channels)]
                          if planar else [b"".join(chunk)])
                expected.append((zlib.adler32(b"".join(planes), 0), [zlib.adler32(p, 0) for p in planes]))
            actual = []
            for exe in (stock, selected):
                frames = render(exe, transport, label, layout, size, encoded)
                sums = []
                for frame in frames:
                    whole, components = SUMS.search(frame).groups()
                    sums.append((int(whole, 16), [int(value, 16) for value in components.split()]))
                if sums != expected:
                    raise ValueError(f"{fmt}/{layout}/{planar}: {exe} frame or plane checksum mismatch")
                actual.append(frames)
            if actual[0] != actual[1]:
                raise ValueError(f"{fmt}/{layout}/{planar}: frame fields differ")
            observed += len(actual[0])
    print(f"ashowinfo: 12 PCM outputs, {observed} identical frame descriptions and independently checked plane sums")


def check_side_data(stock, selected):
    source = Path(__file__).resolve().with_name("side_data.c")
    with tempfile.TemporaryDirectory() as tmp:
        observed = []
        for i, exe in enumerate((stock, selected)):
            client = build_test_client(exe.resolve().parent, source, Path(tmp) / f"side-data-{i}")
            observed.append(subprocess.check_output([client]))
    if observed[0].count(b"plane_checksums:") != 48 or observed[0] != observed[1]:
        raise ValueError("side data logs, severity or frame descriptions differ")
    print("ashowinfo: 48 zero-copy frames and their valid, unknown and undersized side data matched in four rounding modes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--native", action="store_true", help="also link the side-data observer against each build")
    args = p.parse_args()
    check(args.stock, args.selected)
    if args.native:
        check_side_data(args.stock, args.selected)
