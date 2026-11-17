"""Compare EVC slice results, including partial refusals, with FFmpeg's original functions."""
import argparse
from itertools import product
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.bit_fixtures import ue


def cases():
    rng = random.Random(32091)
    # The syntax and bit offsets vary independently of the native parsing code.
    for single, arbitrary, tile, kind, mmvd, alf, chroma, idr in product(
            (0, 1), (0, 1), (0, 1), (0, 1, 2, 5), (0, 1), (0, 1), range(4), (0, 1)):
        id = rng.choice((0, 1, 7, 31))
        width = rng.choice((1, 4, 9, 16))
        bits = ue(id)
        if not single:
            bits += str(tile) + f"{(1 << width) - 1:0{width}b}"
            if not tile:
                if arbitrary:
                    bits += "1" + ue(2) + ue(1) + ue(7) + ue(65539)
                else:
                    bits += f"{(1 << width) // 2:0{width}b}"
        bits += ue(kind)
        if idr:
            bits += "1"
        if mmvd and kind in (0, 1):
            bits += "1"
        # All ALF combinations include readable bits after the syntax.
        bits += "".join(rng.choices("01", k=58))
        lead = rng.randrange(8)
        bits = "1" * lead + bits
        n = (len(bits) + 7) // 8
        data = int(bits.ljust(n * 8, "0"), 2).to_bytes(n, "big")
        poc = rng.choice((0, 4, 8, 16))
        opts = (lead, 0, id, single, arbitrary, width, mmvd, alf, chroma, poc, idr)
        for declared in (len(bits), rng.randrange(len(bits) + 1)):
            yield struct.pack(">HH11B", n, declared, *opts) + data
    for remaining in (0, 438, 439, 440, 65535):
        bits = ue(0) + "0" + "101" + "1" + ue(remaining)
        if remaining <= 438:
            bits += ue(1) * (remaining + 1) + ue(2)
        n = (len(bits) + 7) // 8
        data = int(bits.ljust(n * 8, "0"), 2).to_bytes(n, "big")
        yield struct.pack(">HH11B", n, len(bits), 0, 0, 0, 0, 1, 3, 0, 0, 1, 0, 0) + data
    for first in range(512):
        data = struct.pack(">H", first << 7) + rng.randbytes(8)
        for avail, id in ((0, 32), (1, 0), (2, 0)):
            yield struct.pack(">HH11B", len(data), 80, 0, avail, id, 1, 0, 1, 0, 0, 1, 0, 0) + data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("library", type=Path)
    args = p.parse_args()
    lib = args.library.resolve()
    exe = lib.parent / "check-evc-slice"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE.parent / "service_check.mk",
                    f"CHECK_SOURCE={HERE / 'probe.c'}", f"CHECK_LIB={lib}", f"CHECK_OUT={exe}", exe],
                   cwd=args.stock, check=True)
    subprocess.run([exe], input=b"".join(cases()), check=True)


if __name__ == "__main__":
    main()
