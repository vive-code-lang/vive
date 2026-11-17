"""Compare the restoration filters' public audio frames and timestamps."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile
from upstream.api_client import build_test_client


def observe(ffmpeg, directory):
    test = build_test_client(ffmpeg.resolve().parent, Path(__file__).with_name("live.c"), directory / "restoration")
    data = subprocess.check_output([test])
    pos = 0
    while pos < len(data):
        header = struct.unpack_from("=4Iq", data, pos)
        begin = pos + 24
        pos = begin + header[2] * 16
        yield header, data[begin:pos]


def check(stock, candidate):
    with tempfile.TemporaryDirectory() as scratch:
        original, current = (list(observe(exe, Path(scratch))) for exe in (stock, candidate))
    if len(original) != len(current):
        raise ValueError(f"stock emitted {len(original)} frames, candidate emitted {len(current)}")
    for (expected, left), (actual, right) in zip(original, current):
        if expected != actual:
            raise ValueError(f"restoration frame {expected} != {actual}")
        if left != right:
            i = next(i for i, (a,b) in enumerate(zip(left,right)) if a != b) // 8
            raise ValueError(f"graph {expected[0]}, frame {expected[1]}, channel {i // expected[2]}, "
                             f"sample {i % expected[2]}: {left[i*8:i*8+8].hex()} / {right[i*8:i*8+8].hex()}")
    cases = len({header[0] for header, _ in original})
    samples = sum(h[2]*2 for h,_ in original)
    print(f"adeclick/adeclip: {cases} held/writable graphs, {len(original)} frames and "
          f"{samples} plane samples matched across four rounding modes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
