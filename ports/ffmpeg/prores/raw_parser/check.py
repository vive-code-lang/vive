"""Exercise complete and partial ProRes RAW headers on one reused parser."""
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from upstream.parser_check import main


def header(n=72, *, declared=None, magic=b"prrf", header_size=62, version=0, vendor=b"peac"):
    fields = struct.pack(">I4sHBB4sHH", n if declared is None else declared, magic, header_size,
                         0, version, vendor, 65535, 2161)
    return fields.ljust(n, b"\0")[:n]


def packets(samples):
    raw, hq = (int.from_bytes(tag, "little") for tag in (b"aprn", b"aprh"))
    for n in range(22):
        yield hq if n & 1 else raw, header(n)
    for vendor in (b"atm0", b"none", b"peac", b"none"):
        yield 0, header(version=1, vendor=vendor)
    yield raw, header(declared=71)
    yield hq, header(magic=b"prrg")
    yield raw, header(header_size=61)
    yield hq, header(version=255)
    yield 0xffffffff, header()
    for sample in samples:
        yield 0, sample.read_bytes()


if __name__ == "__main__":
    main("prores_raw", packets)
