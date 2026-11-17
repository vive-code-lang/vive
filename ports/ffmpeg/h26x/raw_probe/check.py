"""Compare raw video detection scores, including damaged and ambiguous Annex B inputs."""
import argparse
from collections import Counter
import itertools
import json
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h264_nal_check import pack_bits, ue

START = b"\0\0\1"
FORMATS = ("h264", "hevc", "vvc", "mpegvideo", "vc1", "h261", "h263", "m4v")


def avc(sps=0, pps=0, kind=5, count=1):
    sequence = (START + b"\x67\x42\0\x0a" + pack_bits(ue(sps)) +
                START + b"\x68" + pack_bits(ue(pps) + ue(sps)))
    return sequence + (START + bytes([0x60 | kind]) + pack_bits(ue(0) + ue(2) + ue(pps)) + b"\x80") * count


def units(kinds, vvc):
    return b"".join(START + ((kind << (3 if vvc else 9)) | 1).to_bytes(2, "big")
                    for kind in kinds)


def picture_codes():
    def unit(code, payload=b"\xff"):
        return START + bytes([code]) + payload

    picture = unit(0)
    seq = unit(15, b"\xc2" + b"\xff" * 6)
    entry = unit(14, b"\xff" * 3)
    for intra, inter in itertools.product((False, True), repeat=2):
        header = bytearray(11 + 64 * (intra + inter))
        header[6] = 0x20
        header[7] = int(intra) * 2
        header[7 + int(intra) * 64] |= int(inter)
        valid = unit(0xb3, header)
        for code, count in itertools.product((1, 2, 0xae, 0xaf, 0xb0), (1, 2, 4)):
            sequence = valid + (picture + unit(code)) * count
            for suffix in (b"", unit(0xba), unit(0xb6), unit(0xe0), unit(0xc0)):
                yield sequence + suffix
        for cut in range(len(valid)):
            yield valid[:cut] + picture + unit(1)
        for value in (0, 1, 2, 0x80):
            header[-1] = value
            yield unit(0xb3, header) + picture + unit(1)
    for field, kind in itertools.product(range(256), range(9, 17)):
        yield unit(15, bytes([field]) + b"\xff" * 6) + entry + unit(kind) * 2
    for count in range(6):
        for order in itertools.permutations([seq, entry, unit(13, b"\x80") * count]):
            yield b"".join(order)


def picture_headers():
    def h261(groups, full, offset):
        bits = "1" * (8 + offset)
        for group in groups:
            bits += f"{(0x10000 | group << 12 | full << 3):032b}" + "11111111"
        return pack_bits(bits)

    for offset, full in itertools.product(range(8), (0, 1)):
        order = [0, 1, 3, 5] if not full else list(range(13))
        for count in range(15):
            yield h261((order * 4)[:count], full, offset)
        for group in range(16):
            yield h261(order + [group] + order, full, offset)
    for kind, time, marked, intra, forbidden in itertools.product(range(8), (0, 1), (0, 1), (0, 1), (0, 1)):
        data = bytearray()
        for picture in range(8):
            raw = 0x80000000 | (time * picture) << 18 | marked << 17 | kind << 10 | intra << 9 | forbidden << 5
            data += raw.to_bytes(6, "big") + b"\xfa"
            yield bytes(data)
    def object_code(kind):
        return START + bytes([kind, 0xff])
    for count, extra in itertools.product(range(7), range(256)):
        yield (object_code(0) + object_code(0x20) + object_code(0xb6) * count + object_code(extra))


def cases():
    h264 = avc()
    hevc = units([32, 33, 34, 16], False)
    vvc = units([15, 16, 7], True)
    yield b""
    yield from picture_codes()
    yield from picture_headers()
    for n in range(257):
        yield h264[:n]
        yield hevc[:n]
        yield vvc[:n]
    for seq in itertools.permutations([15, 16, 7]):
        yield units(seq, True)
    for seq in itertools.permutations([32, 33, 34, 16]):
        yield units(seq, False)
    for sps, pps, count in itertools.product([0, 1, 31, 32, 33], [0, 63, 64, 255, 256, 257], range(1, 6)):
        yield avc(sps, pps, 1, count)
        yield avc(sps, pps)
    for zeroes in range(8):
        yield h264 + (START + b"\x00\0\0") * zeroes
        yield h264 + (START + b"\x00\x01\x01") * zeroes
    for header in range(65536):
        nal = START + header.to_bytes(2, "big") + b"\x80\xff\xbf"
        yield hevc + nal
        yield vvc + nal
        yield h264 + nal
    rng = random.Random(264266)
    for _ in range(1024):
        data = bytearray()
        for _ in range(rng.randrange(12)):
            data += b"\0" * rng.randrange(4) + START + rng.randbytes(rng.randrange(15))
        yield bytes(data)


def reports(build, request):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "raw-probe-client"],
                   cwd=build, check=True)
    return subprocess.check_output([build / "raw-probe-client"], input=request)


def check(stock, candidate, samples):
    inputs = list(cases())
    request = b"".join(struct.pack(">I", len(b)) + b for b in inputs)
    old, new = (reports(build, request) for build in (stock, candidate))
    if len(new) != len(inputs) * len(FORMATS) or old != new:
        for i, (a, b) in enumerate(zip(old, new)):
            if a != b:
                raise AssertionError((i // len(FORMATS), FORMATS[i % len(FORMATS)], a, b, inputs[i // len(FORMATS)].hex()))
        raise AssertionError((len(old), len(new)))
    scores = [Counter(new[i::len(FORMATS)]) for i in range(len(FORMATS))]
    if scores[0][51] == 0 or scores[1][51] == 0 or any(scores[2][v] == 0 for v in (12, 25, 51)):
        raise AssertionError(scores)
    if any(scores[3][v] == 0 for v in (12, 25, 51)) or any(scores[4][v] == 0 for v in (12, 26)):
        raise AssertionError(scores)
    for index, expected in ((5, (25, 50)), (6, (25, 50)), (7, (5, 25, 50))):
        if any(not scores[index][score] for score in expected):
            raise AssertionError((FORMATS[index], scores[index]))
    clips = {}
    for path in samples:
        data = path.read_bytes()
        found = [subprocess.check_output([build / "ffprobe", "-v", "error", "-show_entries",
                                          "format=format_name,probe_score:stream=codec_name,width,height",
                                          "-of", "json", "pipe:0"], input=data)
                 for build in (stock, candidate)]
        frames = [subprocess.check_output([build / "ffmpeg", "-v", "error", "-threads", "1", "-i",
                                          "pipe:0", "-frames:v", "3", "-f", "framecrc", "pipe:1"],
                                         input=data) for build in (stock, candidate)]
        if found[0] != found[1] or frames[0] != frames[1] or b"0," not in frames[0]:
            raise AssertionError(path)
        clips[path.name] = json.loads(found[0])["format"]
    return {"buffers": len(inputs), "scores": scores, "streams": clips}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("samples", nargs="*", type=Path)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    result = check(args.stock.resolve(), args.candidate.resolve(), args.samples)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['buffers']} buffers, {len(result['streams'])} autodetected and decoded streams")
