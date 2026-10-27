"""Interleave independent and dependent E-AC-3 from the pinned stock and fixture-only encoders."""
import argparse
from pathlib import Path
import subprocess


def frames(wire):
    pos = 0
    while pos < len(wire):
        assert wire[pos:pos + 2] == b"\x0b\x77"
        size = ((int.from_bytes(wire[pos+2:pos+4], "big") & 2047) + 1) * 2
        assert size <= len(wire) - pos
        yield wire[pos:pos + size]
        pos += size


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "dependent_encoder", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    pcm = b"".join(((i * 47) % 27011 - 14000).to_bytes(2, "little", signed=True) for i in range(6144))
    options = ["-nostdin", "-v", "error", "-f", "s16le", "-ar", "48000", "-ac", "2", "-i", "pipe:0",
               "-c:a", "eac3", "-b:a", "192k", "-f", "eac3", "pipe:1"]
    streams = [subprocess.run([binary, *options], input=pcm, capture_output=True, check=True).stdout
               for binary in (args.stock, args.dependent_encoder)]
    wire = b"".join(a + b for a, b in zip(*map(frames, streams), strict=True))
    decoded = subprocess.run([args.stock, "-v", "error", "-xerror", "-err_detect", "crccheck+explode",
                              "-f", "eac3", "-i", "pipe:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"],
                             input=wire, capture_output=True, check=True).stdout
    assert len(decoded) == 3072 * 4 * 2
    args.output.write_bytes(wire)
