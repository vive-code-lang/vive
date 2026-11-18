"""Exercise VP8 frame tags, truncated keyframes, and packets from upstream IVF streams."""
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from upstream.parser_check import main


def packets(samples):
    dimensions = struct.pack("<HH", 0xffff, 0xc201)
    key = b"\x00\x00\x00\x9d\x01\x2a" + dimensions
    for n in range(len(key) + 1):
        yield 0, key[:n]
    for profile in range(8):
        for frame_type in (0, 1):
            yield 0, bytes([profile << 1 | frame_type]) + key[1:]
    yield 0, key[:3] + b"\xaa\xbb\xcc" + dimensions
    yield 0, key[:6] + bytes(4)
    for sample in samples:
        with sample.open("rb") as stream:
            header = stream.read(32)
            if header[:4] != b"DKIF" or header[8:12] != b"VP80":
                raise ValueError(f"{sample} is not a VP8 IVF stream")
            while record := stream.read(12):
                size, _ = struct.unpack("<IQ", record)
                data = stream.read(size)
                if len(data) != size:
                    raise ValueError(f"truncated packet in {sample}")
                yield 0, data


if __name__ == "__main__":
    main("vp8", packets)
