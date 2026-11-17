"""Compare HDR10+ decoding, partial writes, size queries and both encoding buffers with FFmpeg."""
import argparse
from itertools import product
from pathlib import Path
from random import Random
import subprocess

HERE = Path(__file__).resolve().parent


def payload(windows, geometry, counts, curved, saturation, dimensions=(2, 3)):
    bits = []

    def put(value, width):
        bits.append(f"{value:0{width}b}")

    def grid(enabled):
        put(enabled, 1)
        if enabled:
            rows, cols = dimensions
            put(rows, 5)
            put(cols, 5)
            for i in range(rows * cols):
                put((3 * i + 1) % 16, 4)

    put(12, 8)
    put(windows, 2)
    for w in range(1, windows):
        for width in (16, 16, 16, 16, 16, 16, 8, 16, 16, 16, 1):
            put((455 * w + width) % (1 << width), width)
    put(12001, 27)
    grid(geometry & 1)
    for w in range(windows):
        for i in range(4):
            put(1171 * w + 1513 * i + 27, 17)
        put(counts, 4)
        for i in range(counts):
            put(3 * i + 4, 7)
            put(3001 * i + 2, 17)
        put(100 + w, 10)
    grid(geometry >> 1)
    for w in range(windows):
        on = (curved >> w) & 1
        put(on, 1)
        if on:
            put(2000, 12)
            put(1050, 12)
            put(counts, 4)
            for i in range(counts):
                put(71 * i + 1, 10)
        on = (saturation >> w) & 1
        put(on, 1)
        if on:
            put(39, 6)
    data = "".join(bits)
    return int(data.ljust((len(data) + 7) // 8 * 8, "0"), 2).to_bytes((len(data) + 7) // 8, "big")


def packets():
    for args in product((1, 2, 3), range(4), (0, 4, 15), (0, 5, 7), (0, 3, 7)):
        yield payload(*args)
    for dims in ((0, 5), (1, 2), (26, 9), (25, 25)):
        data = payload(3, 3, 15, 7, 7, dims)
        for i in range(len(data) + 1):
            yield data[:i]
    random = Random(209440)
    for n in range(909):
        yield random.randbytes(n)


def run(stock, vive):
    upstream = (stock / "src").resolve()
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk",
                    f"HDRPLUS_STOCK_SRC={upstream}/libavutil/hdr_dynamic_metadata.c",
                    "hdrplus-client"], cwd=vive, check=True)
    imports = subprocess.check_output(["nm", "-u", vive / "libavutil/hdr_dynamic_metadata.o"], text=True)
    assert all("vive_" + name in imports for name in ("hdrplus_size", "hdrplus_transfer"))
    wire = b"".join(len(data).to_bytes(4, "big") + data for data in packets())
    subprocess.run([vive / "hdrplus-client"], input=wire, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    run(args.stock.resolve(), args.vive.resolve())
