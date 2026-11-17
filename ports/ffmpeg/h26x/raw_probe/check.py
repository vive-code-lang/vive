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


def avc(sps=0, pps=0, kind=5, count=1):
    sequence = (START + b"\x67\x42\0\x0a" + pack_bits(ue(sps)) +
                START + b"\x68" + pack_bits(ue(pps) + ue(sps)))
    return sequence + (START + bytes([0x60 | kind]) + pack_bits(ue(0) + ue(2) + ue(pps)) + b"\x80") * count


def units(kinds, vvc):
    return b"".join(START + ((kind << (3 if vvc else 9)) | 1).to_bytes(2, "big")
                    for kind in kinds)


def cases():
    h264 = avc()
    hevc = units([32, 33, 34, 16], False)
    vvc = units([15, 16, 7], True)
    yield b""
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
    if len(new) != len(inputs) * 3 or old != new:
        for i, (a, b) in enumerate(zip(old, new)):
            if a != b:
                raise AssertionError((i // 3, i % 3, a, b, inputs[i // 3].hex()))
        raise AssertionError((len(old), len(new)))
    scores = [Counter(new[i::3]) for i in range(3)]
    if scores[0][51] == 0 or scores[1][51] == 0 or any(scores[2][v] == 0 for v in (12, 25, 51)):
        raise AssertionError(scores)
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
