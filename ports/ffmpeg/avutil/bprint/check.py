"""Compare the public AVBPrint state transitions and ffprobe's XML writer."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import xml.etree.ElementTree as ET


HERE = Path(__file__).resolve().parent


def observe(library, probe, source, cc, work):
    exe = work / probe
    subprocess.run([cc, "-std=c11", "-I", source, HERE / "public.c", library,
                    "-Wl,-rpath," + str(library.parent), "-o", exe], check=True)
    return subprocess.check_output([exe]).splitlines()


def compare(stock, checked, source, cc, commands):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        expected, actual = (observe(lib.resolve(), name, source, cc, work)
                            for lib, name in ((stock, "stock"), (checked, "checked")))
        if expected != actual:
            i = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                     min(len(expected), len(actual)))
            left, right = (rows[i] if i < len(rows) else b"<end>" for rows in (expected, actual))
            at = next((j for j, (a, b) in enumerate(zip(left, right)) if a != b),
                      min(len(left), len(right)))
            lo = max(0, at - 20)
            raise ValueError(f"record {i + 1}, byte {at}, {left[:55]!r}: "
                             f"stock {left[lo:at + 60]!r}, checked {right[lo:at + 60]!r}")
        print(f"{len(expected)} public AVBPrint and av_escape state observations matched")
        if commands:
            filename = """<&'">.bin"""
            (work / filename).write_bytes(b"fixture")
            args = ["-v", "error", "-f", "data", "-show_entries", "format=filename",
                    "-of", "xml", "-i", filename]
            left, right = (subprocess.check_output([cmd.resolve(), *args], cwd=work) for cmd in commands)
            if left != right or ET.fromstring(right).find("format").get("filename") != filename:
                raise ValueError((left, right))
            print("ffprobe XML bytes matched and parsed to the original filename")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("--source", required=True, type=Path, help="pinned FFmpeg source tree")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--commands", nargs=2, type=Path, metavar=("STOCK_FFPROBE", "CHECKED_FFPROBE"))
    args = parser.parse_args()
    compare(args.stock, args.checked, args.source.resolve(), args.cc, args.commands)
