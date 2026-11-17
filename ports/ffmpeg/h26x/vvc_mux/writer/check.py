"""Compare VVC configuration bytes, AVIO write calls and diagnostics with FFmpeg 8.1.1."""
import argparse
from pathlib import Path
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent
START = re.compile(rb"\x00\x00(?:\x00)?\x01")


def initial_config(path):
    record = bytearray()
    pending = b""
    with path.open("rb") as stream:
        while chunk := stream.read(65536):
            parts = START.split(pending + chunk)
            pending = parts.pop()
            for unit in parts:
                if len(unit) < 2:
                    continue
                kind = unit[1] >> 3
                if kind <= 11:
                    return bytes(record)
                if kind in (12, 14, 15, 16, 23, 24):
                    record += b"\0\0\1" + unit
    return bytes(record)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("library", type=Path)
    p.add_argument("samples", type=Path)
    a = p.parse_args()
    lib = a.library.resolve()
    exe = lib.parent / "check-vvc-mux-writer"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE.parents[1] / "service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={lib}",
                    f"CHECK_OUT={exe}", exe], cwd=a.stock_build, check=True)
    records = set()
    for name in ("vvc", "vvc-conformance"):
        for path in sorted((a.samples / name).iterdir()):
            if path.suffix.lower() in (".bit", ".bin", ".vvc", ".h266"):
                if record := initial_config(path):
                    records.add(record)
    inputs = b"".join(struct.pack(">I", len(record)) + record for record in sorted(records))
    subprocess.run([exe], input=inputs, check=True)


if __name__ == "__main__":
    main()
