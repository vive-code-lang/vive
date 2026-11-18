"""Compare JPEG 2000 marker handling and subsequent frame recovery in two builds."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def marker(tag, payload):
    return struct.pack(">BBH", 0xff, tag, len(payload) + 2) + payload


def box(tag, payload):
    return struct.pack(">I4s", len(payload) + 8, tag) + payload


def cases(src):
    tile = src.index(b"\xff\x90")
    for end in range(1, src.index(b"\xff\x93") + 2):
        yield src[:end]
    # Main and tile headers have different legal sets and active style arrays.
    payloads = {
        0x50: "000200000800", 0x51: "", 0x52: "00000001000004040001",
        0x53: "00000004040001", 0x55: "00500100000013", 0x57: "008100",
        0x58: "008100", 0x59: "0001", 0x5c: "2048", 0x5d: "002048",
        0x5e: "000003", 0x5f: "00000001010100", 0x60: "000000000100",
        0x61: "0000", 0x63: "00100020", 0x64: "000142", 0x90: "00000000000e0001",
    }
    for tag, hex_bytes in payloads.items():
        record = bytes.fromhex(hex_bytes)
        for data in (record, record[:-1], bytes([255]) * len(record)):
            seg = marker(tag, data)
            yield src[:tile] + seg + src[tile:]
            yield (src[:tile+6] + struct.pack(">I", 0) + src[tile+10:tile+12] +
                   seg + src[tile+12:])
    signature = box(b"jP  ", bytes.fromhex("0d0a870a"))
    stream = box(b"jp2c", src)
    meta = [
        (b"colr", bytes.fromhex("01000000000011")),
        (b"res ", box(b"resd", struct.pack(">HHHHBB", 72, 1, 300, 1, 2, 1))),
        (b"pclr", bytes.fromhex("000203070f03018000ff02040003")),
        (b"cdef", struct.pack(">HHHH", 1, 0, 0, 1)),
    ]
    for tag, data in meta:
        for n in range(len(data)+1):
            yield signature + box(b"jp2h", box(tag, data[:n])) + stream
    yield signature + box(b"jp2h", b"".join(box(tag, payload) for tag, payload in meta)) + stream
    for length in (0, 15, len(src)+16, 2**32):
        yield signature + struct.pack(">I4sQ", 1, b"jp2c", length) + src


def sequence(encoder):
    raw = bytes((i*23+i//13) & 255 for i in range(32*24))
    args = [encoder, "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "gray", "-s", "32x24",
            "-i", "pipe:0", "-c:v", "jpeg2000", "-format", "j2k", "-pred", "1",
            "-f", "image2pipe", "pipe:1"]
    valid = subprocess.run(args, input=raw, capture_output=True, check=True).stdout
    for packet in cases(valid):
        for strict in (0, 2):
            yield struct.pack("<BI", 1 | 4 | strict, len(packet)) + packet
            yield struct.pack("<BI", 0, len(valid)) + valid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    data = b"".join(sequence(args.stock / "ffmpeg"))
    with tempfile.TemporaryDirectory() as tmp:
        packets = Path(tmp) / "packets"
        packets.write_bytes(data)
        outputs = []
        for build in (args.stock, args.vive):
            client = Path(tmp) / "probe"
            compile_client(build, HERE / "check.c", client)
            with packets.open("rb") as source:
                p = subprocess.run([client], stdin=source, capture_output=True, check=True)
            stats = next(line for line in p.stderr.splitlines() if line.startswith(b"packets="))
            outputs.append((stats, p.stdout))
        if outputs[0] != outputs[1]:
            raise ValueError(f"JPEG 2000 session mismatch {outputs[0][0]} / {outputs[1][0]}")
        print(f"{len(p.stdout):,} transcript bytes matched, {stats.decode()}")


if __name__ == "__main__":
    main()
