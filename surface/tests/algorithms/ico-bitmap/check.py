"""Check ICO header rewrites through the ordinary Surface, Core and native entry points."""
import argparse
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_tape import Case, Entry, check


def cases():
    rows = json.loads((HERE / "CASES.json").read_text())
    for r in rows:
        original = bytearray((17 * i + 3) % 256 for i in range(65))
        struct.pack_into("<I", original, 10, 0)
        struct.pack_into("<I", original, 22, r["height"])
        struct.pack_into("<H", original, 28, r["depth"])
        struct.pack_into("<I", original, 46, r["colors"])
        final = bytearray(original)
        struct.pack_into("<I", final, 10, r["offset"])
        struct.pack_into("<I", final, 22, r["out_height"])
        struct.pack_into("<I", final, 46, r["stored"])
        words = int(r["accepted"]), r["depth"], r["palette"]
        yield Case(r["name"], bytes(original), (r["directory"],), words, bytes(final))
    for name, buf, palette in (("missing-DIB-byte", bytes(range(53)), 0),
                               ("empty-packet", b"", 0), ("directory-out-of-domain", b"!" * 54, 2**32)):
        yield Case(name, buf, (palette,), None, buf)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc")
    p.add_argument("--source", type=Path, default=HERE / "source.vive",
                   help="Surface entry providing rewrite for the same packet cases")
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ico-bytes-") as tmp:
        check(args.source.resolve(), [Entry("rewrite", True, 3, list(cases()))],
              Path(tmp), lake=args.lake, cc=args.cc)


if __name__ == "__main__":
    main()
