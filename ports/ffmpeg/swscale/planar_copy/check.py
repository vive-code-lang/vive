"""Compare same-size sample precision changes, dithering, and missing-plane fills."""
from pathlib import Path
import itertools
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from swscale.registered.check import main


def cases():
    pairs = []
    for family in ("yuv420p", "yuv444p", "gbrp", "gray"):
        forms = [family, *(family + str(bits) + endian
                           for bits in (9, 10, 12, 14, 16) for endian in ("be", "le"))]
        pairs.extend(itertools.product(forms, repeat=2))
    pairs.extend((fmt, out) for fmt in ("gray", "gray16be", "yuv420p", "yuv420p10le", "gbrp10be")
                 for out in ("yuva420p", "yuva420p10be", "yuva420p16le", "gbrap10le"))
    pairs.extend((fmt, out) for fmt in ("nv12", "p010le", "p016be") for out in ("nv12", "p010be", "p016le"))
    for src, dst in pairs:
        for w, h, si, di, split in ((1, 1, 0, 0, 0), (7, 3, 0, 15, 0), (8, 16, 15, 0, 2),
                                    (9, 17, 5, 10, 2), (35, 19, 15, 15, 4)):
            for dither in (0, 1):
                yield src, dst, w, h, si, di, 16, split, 0, w, h, 16, -1, -1, dither
    for src, dst in (("yuv420p10le", "yuv420p14le"), ("gbrp16be", "gbrp9le"),
                     ("p010le", "p016le"), ("gray16le", "gray16be")):
        for pitch_sign in (0, 15):
            yield src, dst, 17, 5, pitch_sign, pitch_sign, 32, 0, 0, 17, 5, 16, -1, -1, 1, 1


if __name__ == "__main__":
    main(__doc__, cases)
