"""Compare complete EVC parameter records and the bit cursor against pinned FFmpeg."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.bit_fixtures import ue, se


def u(value, width):
    return f"{value:0{width}b}"


def bits_to_bytes(bits):
    bits += "0" * (-len(bits) % 8)
    return int(bits or "0", 2).to_bytes(len(bits) // 8, "big")


def hrd(seed, count):
    return (ue(count) + u(seed % 16, 4) + u((seed + 3) % 16, 4) +
            "".join(ue(3 + i) + ue(40 + i) + str(i & 1) for i in range(count + 1)) +
            "".join(u((seed + k) % 32, 5) for k in (2, 7, 14, 19)))


def vui(seed, bad):
    bits = ("1" + u(255, 8) + u(13, 16) + u(17, 16) + "11" + "111111" +
            u(11, 8) + u(9, 8) + u(5, 8) + "1" + ue(2) + ue(5))
    bits += "111" + u(1001, 32) + u(48000, 32) + "1"
    bits += "1" + hrd(seed, 32 if bad == "hrd" else seed % 5 + 1)
    bits += "1" + hrd(seed + 1, seed % 2) + "1111"
    return bits + "".join(ue(i) for i in (1, 3, 5, 7, 123, 300))


def sps(seed, bad=""):
    f = lambda n: str((seed >> n) & 1)
    crop = seed & 16
    rpl, pocs = (seed >> 2) & 1, (seed >> 3) & 1
    chroma = 4 if bad == "chroma" else seed % 4
    bits = ue(16 if bad == "id" else seed % 16) + u(seed % 256, 8) + u(seed ^ 17, 8)
    bits += "10100110" * 8 + ue(chroma) + ue(1920) + ue(1080) + ue(2) + ue(4)
    bits += f(0) + ("".join(ue(k) for k in (3, 2, 6, 12, 5)) if seed & 1 else "")
    bits += f(1) + (ue(4) + ue(7) if seed & 2 else "")
    bits += f(0) + ("10110" if seed & 1 else "")
    bits += f(1) + ("1" + ue(9) if seed & 2 else "")
    bits += f(0) + ("1" if seed & 1 else "") + f(1) + ("1" if seed & 2 else "")
    bits += "101" + str(rpl) + str(pocs) + "11"
    if pocs:
        bits += ue(13 if bad == "poc" else seed % 13)
    if not pocs or not rpl:
        gop = 6 if bad == "gop" else seed % 5
        bits += ue(gop) + (ue(7) if not gop else "")
    if not rpl:
        bits += ue(3)
    else:
        maximum = 16 if bad == "buffer" else 15
        same = (seed >> 1) & 1
        bits += ue(maximum) + "1" + str(same)
        for k in range(2 - same):
            count = 64 if bad == "lists" else (63 if bad == "maxlists" else 3)
            bits += ue(count + (256 if bad == "wide-list" else 0))
            for j in range(count):
                deltas = ((), (6, 0, -9, 8), (-1, 9, -22))[j % 3]
                bits += ue(16 if bad == "refs" else len(deltas))
                bits += "".join(ue(abs(v)) + (str(int(v < 0)) if v else "") for v in deltas)
    bits += str(int(bool(crop))) + ("".join(ue(v) for v in (9, 3, 7, 5)) if crop else "")
    if chroma:
        same = seed & 1
        bits += "1" + str(same) + "1"
        for _ in range(2 - same):
            bits += ue(58 if bad == "qp" else (260 if bad == "wide-qp" else 4))
            bits += "".join(u(3 * j, 6) + se(j - 3) for j in range(5))
    bits += "1" + vui(seed, bad)
    return bits


def pps(seed, bad=""):
    single = seed & 1
    bits = ue(64 if bad == "id" else seed % 64) + ue(16 if bad == "sps" else seed % 16 + (256 if bad == "wide-sps" else 0))
    bits += ue(6) + ue(17) + ue(9) + "1" + str(single)
    cols = rows = 0
    if not single:
        cols = 20 if bad == "cols" else seed % 20
        rows = 22 if bad == "rows" else seed % 22
        uniform = (seed >> 1) & 1
        bits += ue(cols) + ue(rows) + str(uniform)
        if not uniform:
            bits += "".join(ue(i + 2) for i in range(cols + rows))
        bits += "1" + ue(4)
    length = 16 if bad == "length" else seed % 16
    bits += ue(length + (256 if bad == "wide-length" else 0)) + "1"
    bits += "".join(u(i % (2 << length), length + 1) for i in range((rows + 1) * (cols + 1)))
    return bits + "1" + u(23, 5) + "111" + ue(5)


def cases(sample):
    rng = random.Random(6831)
    for i in range(64):
        for picture, make, failures in ((0, sps, ("id", "chroma", "poc", "gop", "buffer", "lists", "refs", "qp", "hrd")),
                                         (1, pps, ("id", "sps", "cols", "rows", "length"))):
            start = i % 8
            for j, failure in enumerate(("", *failures)):
                syntax = "1" * start + make(i, failure)
                yield bits_to_bytes(syntax), len(syntax), picture | ((i == j == 0) << 1), start, 0
            good = "1" * start + make(i)
            encoded = bits_to_bytes(good)
            yield encoded, len(good), picture, start, 1
            # Preserve physical following bytes while moving the declared end.
            for end in (start, start + 8, len(good) // 2, len(good) - 3):
                yield encoded, end, picture, start, 0
            for _ in range(8):
                damaged = bytearray(encoded)
                bit = rng.randrange(start, len(good))
                damaged[bit // 8] ^= 128 >> (bit % 8)
                yield bytes(damaged), len(good), picture, start, 0
    for fault in ("maxlists", "wide-list", "wide-qp"):
        syntax = sps(63, fault)
        yield bits_to_bytes(syntax), len(syntax), 0, 0, 0
    for fault in ("wide-length", "wide-sps"):
        syntax = pps(43, fault)
        yield bits_to_bytes(syntax), len(syntax), 1, 0, 0
    src = sample.read_bytes()
    offset = 0
    while len(src) - offset >= 4:
        length = struct.unpack_from(">I", src, offset)[0]
        nal = src[offset + 4:offset + 4 + length]
        if len(nal) != length or length < 2:
            break
        kind = (nal[0] >> 1) - 1
        if kind in (24, 25):
            for end in range((length - 2) * 8 + 1):
                yield nal[2:], end, kind - 24, 0, 0
        offset += 4 + length


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("library", type=Path)
    parser.add_argument("sample", type=Path)
    args = parser.parse_args()
    library = args.library.resolve()
    exe = library.parent / "evc-parameter-check"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE.parent / "service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={library}", f"CHECK_OUT={exe}", exe],
                   cwd=args.stock, check=True)
    records = b"".join(struct.pack(">IIBBB", len(data), end, kind, start, refuse) + data
                       for data, end, kind, start, refuse in cases(args.sample))
    subprocess.run([exe], input=records, check=True)


if __name__ == "__main__":
    main()
