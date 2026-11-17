"""Compare native FFmpeg planar lossless scans with known T.81 samples and stock calls."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

MJPEG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(MJPEG))
from jpeg_fixtures import flush, huffman, magnitude, segment
from lossless_check import lossless_refusals
from lossless_fixtures import lossless, prediction


def midrow(method, interval):
    """Encode restart intervals in MCU units, including intervals that cross a scanline."""
    w, h = 7, 9
    samples = bytes((43 * x + y * 17 + 9 * x * y) & 255 for y in range(h) for x in range(w))
    original, _, _ = lossless(w, h, [(1, 1)], predictor=method)
    start = original.index(b"\xff\xda")
    end = start + 2 + int.from_bytes(original[start + 2:start + 4], "big")
    packet = bytearray(original[:start] + segment(221, struct.pack(">H", interval)) + original[start:end])
    _, codes = huffman(0, list(range(17)), 5)
    bits = []
    for i, sample in enumerate(samples):
        x = i % w
        since_restart = i % interval
        if i and not since_restart:
            packet.extend(flush("".join(bits)) + bytes((255, 208 + (i // interval - 1) % 8)))
            bits.clear()
        if since_restart == 0 or (x == 0 and since_restart < w):
            prior = 128
        elif since_restart < w:
            prior = samples[i - 1]
        elif not x:
            prior = samples[i - w]
        else:
            prior = prediction(method, samples[i - 1], samples[i - w], samples[i - w - 1])
        category, suffix = magnitude((sample - prior + 128) % 256 - 128)
        bits.extend((codes[category], suffix))
    return bytes(packet) + flush("".join(bits)) + b"\xff\xd9", samples


def cases():
    gray = [(1, 1)]
    for method in range(1, 8):
        for interval in (3, 11):
            packet, pixels = midrow(method, interval)
            yield f"midrow-{method}-{interval}", packet, pixels
    for precision, point in ((2, 0), (4, 1), (8, 3), (10, 1), (12, 0), (16, 0)):
        packet, pixels, _ = lossless(19, 23, gray, predictor=6, precision=precision,
                                     pt=point, restart_rows=3)
        yield f"gray-{precision}-{point}", packet, pixels
    for name, factors, order, bits, point in (
            ("split-444", [(1, 2)] * 3, [[2], [0], [1]], 8, 0),
            ("422", [(2, 1), (1, 1), (1, 1)], None, 12, 2),
            ("420", [(2, 2), (1, 1), (1, 1)], None, 8, 0)):
        packet, pixels, _ = lossless(19, 23, factors, predictor=5, precision=bits,
                                     pt=point, order=order, restart_rows=2)
        yield name, packet, pixels
    for name, (packet, _) in lossless_refusals().items():
        yield name, packet, None
    packet, _, _ = lossless(13, 7, gray, predictor=4, restart_rows=1)
    sos = packet.index(b"\xff\xda")
    entropy = sos + 2 + int.from_bytes(packet[sos + 2:sos + 4], "big")
    for end in (entropy, entropy + 1, packet.index(b"\xff\xd0"), len(packet) - 4):
        yield f"truncated-{end}", packet[:end] + b"\xff\xd9", None


def decode(tool, packet):
    run = subprocess.run([tool, "-nostdin", "-v", "error", "-threads", "1", "-f", "mjpeg",
                          "-c:v", "mjpeg", "-i", "pipe:0", "-frames:v", "1", "-threads", "1",
                          "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"], input=packet, capture_output=True)
    log = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ PTR", run.stderr)
    return run.returncode, run.stdout, sorted(log.splitlines())


def compare(stock, checked, files):
    def grade(case):
        name, packet, pixels = case
        original, selected = (decode(tool, packet) for tool in (stock, checked))
        assert original == selected, (name, original[0], selected[0], original[2], selected[2])
        if pixels is not None:
            assert original[:2] == (0, pixels), (name, original[0], len(original[1]), len(pixels))
        return dict(name=name, status=selected[0], decoded_bytes=len(selected[1]),
                    independent_pixels=pixels is not None)

    inputs = [*cases(), *((path.name, path.read_bytes(), None) for path in files)]
    with ThreadPoolExecutor() as workers:
        return list(workers.map(grade, inputs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--checked", required=True, type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    results = compare(args.stock.resolve(), args.checked.resolve(), args.files)
    if args.report:
        args.report.write_text(json.dumps(results, indent=2) + "\n")
    print(len(results), "stock comparisons,", sum(r["independent_pixels"] for r in results),
          "independent frame expectations,", sum(r["decoded_bytes"] for r in results), "decoded bytes")
