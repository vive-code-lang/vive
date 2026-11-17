"""Compare FFmpeg's registered dynamic-range readings and forwarded PCM."""
import argparse
import math
from pathlib import Path
import re
import struct
import subprocess
import tempfile

REPORT = re.compile(rb'^\[[^\]]*drmeter[^\]]*\] (Channel \d+: DR: [^\n]+|Overall DR: [^\n]+|No data, dynamic range not measurable)$', re.M)


def run(exe, audio, channels, rate, length, planar, frame):
    graph = f"asetnsamples=n={frame}:p=0,aformat=sample_fmts={'fltp' if planar else 'flt'},drmeter=length={length}"
    args = [exe, "-hide_banner", "-v", "info", "-nostats", "-nostdin", "-filter_threads", "1",
            "-f", "f32le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
            "-af", graph, "-c:a", "pcm_f32le", "-f", "f32le", "pipe:1"]
    proc = subprocess.run(args, input=audio, capture_output=True)
    if proc.returncode or proc.stdout != audio:
        raise ValueError(f"{exe}: status {proc.returncode}, {len(proc.stdout)}/{len(audio)} PCM bytes: {proc.stderr!r}")
    return REPORT.findall(proc.stderr)


def stream(channels, frames, amplitudes, window):
    values = []
    for i in range(frames):
        for ch in range(channels):
            amp = amplitudes[(i // window + ch * 3) % len(amplitudes)]
            values.append(amp * math.sin(.17 * i + ch * .43))
    return struct.pack(f"<{len(values)}f", *values)


def check_rounding(stock, selected):
    from upstream.api_client import build_test_client
    source = Path(__file__).with_name("rounding.c")
    with tempfile.TemporaryDirectory() as tmp:
        reports = []
        for i, binary in enumerate((stock, selected)):
            client = build_test_client(binary.resolve().parent, source, Path(tmp) / str(i))
            reports.append(subprocess.check_output([client]))
        if reports[0] != reports[1] or not all(word in reports[0] for word in (b"Overall DR:", b"No data,")):
            raise ValueError(f"rounding or frame forwarding differs: {reports!r}")
    print("drmeter: 16 registered live graphs matched across four rounding modes")


def check(stock, selected):
    rate = 1000
    tiny = struct.pack("<I", 1)
    # Native binning uses lrintf, including when a sample is infinite or NaN.
    specials = b"".join(struct.pack("<I", bits) for bits in
                        (0, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0x7fc12345,
                         0x7fa00321, 0xff800000, 1, 0x80000001, 0x7f7fffff))
    # Every full block has constant magnitude. The high bin then spans more
    # blocks than the requested top fifth, and the two largest peaks are tied.
    amplitudes = (.75, .75, .75, .375, .125)
    tied = [amplitudes[(i // 10 + ch) % len(amplitudes)] for i in range(207) for ch in range(2)]
    cases = [
        ("empty", 1, ".01", False, 3, b""),
        ("one subnormal", 1, ".01", True, 3, tiny),
        ("exact windows", 2, ".01", False, 7, stream(2, 100, (.2, .91), 10)),
        ("silence", 1, ".01", True, 13, bytes(4 * 103)),
        ("tied bins", 2, ".01", True, 9, struct.pack(f"<{len(tied)}f", *tied)),
        ("clipped peaks", 3, ".013", False, 5, stream(3, 713, (.021, 1.75, .091, 2.31, .11), 13)),
        ("extended planes", 10, ".0235", True, 97, stream(10, 1101, (.19, .91, .37, .072), 24)),
        ("nonfinite", 1, ".01", False, 11, specials * 31),
    ]
    total = 0
    for name, channels, length, planar, frame, audio in cases:
        expected = run(stock, audio, channels, rate, length, planar, frame)
        actual = run(selected, audio, channels, rate, length, planar, frame)
        if not expected or actual != expected:
            raise ValueError(f"{name}: expected {expected!r}, got {actual!r}")
        if name in ("empty", "exact windows") and not any(b"No data" in line for line in expected):
            raise ValueError(f"{name}: missing exact-window report: {expected!r}")
        if name not in ("empty", "exact windows") and not any(b"Overall DR" in line for line in expected):
            raise ValueError(f"{name}: aggregate missing: {expected!r}")
        total += len(audio) // 4
    print(f"drmeter: {len(cases)} matching complete reports and {total} unchanged PCM values")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--native", action="store_true", help="also link the floating environment and ownership fixture")
    args = parser.parse_args()
    check(args.stock, args.selected)
    if args.native:
        check_rounding(args.stock, args.selected)
