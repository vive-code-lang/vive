"""Check ICO header rewrites through the ordinary Surface, Core and native entry points."""
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_tape import Case, Entry, main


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


if __name__ == "__main__":
    entries = [Entry("rewrite", True, 3, list(cases()))]
    main([(HERE / "source.vive", entries), (HERE / "modules/ico_bitmap.vive", entries)])
