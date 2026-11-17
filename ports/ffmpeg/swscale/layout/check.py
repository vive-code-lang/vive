"""Compare complete high-depth and subsampled images. check_chroma.py exercises aliases and page boundaries."""
import itertools
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import main


def nv24_cases():
    # AArch64 selects its 2x2 averaging kernel at widths divisible by 16.
    # Odd incoming slices distinguish its final pair from the portable writer.
    for source in ("nv24", "nv42"):
        for width in (16, 32, 48):
            for padding, si, di in ((0, 0, 0), (7, 2, 2), (11, 1, 4), (17, 3, 7)):
                for split, bottom in ((0, 0), (1, 0), (2, 0), (3, 1), (-2, 1)):
                    yield source, "yuv420p", width, 10, si, di, padding, split, bottom, width, 10, 16
        yield source, "yuv420p", 32, 10, 3, 6, 7, 2, 0, 32, 10, 16 | (1 << 18)


def cases():
    yield from nv24_cases()
    planes = [f"gbr{alpha}p{bits}{end}" for alpha in ("", "a") for bits in (9, 10, 12, 14, 16)
              for end in ("le", "be") if bits != 9 or not alpha]
    packed = [color + end for color in ("rgb48", "bgr48", "rgba64", "bgra64") for end in ("le", "be")]
    pairs = list(itertools.product(planes, packed)) + list(itertools.product(packed, planes))
    tens = ("x2rgb10le", "x2bgr10le")
    planes10 = [fmt for fmt in planes if "9" not in fmt]
    pairs += list(itertools.product(tens, planes10)) + list(itertools.product(planes10, tens))
    yuv = ("yuv420p", "yuva420p", "yuv420p10", "yuva420p10", "yuv420p12",
           "yuv420p14", "yuv420p16", "yuva420p16")
    for fmt in yuv:
        source = fmt if fmt.endswith("p") else fmt + ("le" if sys.byteorder == "little" else "be")
        pairs.extend((source, semiplanar) for semiplanar in ("p010le", "p016le"))
    pairs.extend((src, "yuv420p") for src in ("nv24", "nv42"))
    for name in ("gray16", "grayf32", "gbrp16", "rgba64", "rgb48", "p010", "x2rgb10"):
        pairs.extend(((name + "le", name + "be"), (name + "be", name + "le")))
    for sf, df in pairs:
        for w, h, padding, si, di, split, bottom in (
            (1, 1, 0, 0, 0, 0, 0), (7, 3, 6, 0, 0, 2, 0),
            (17, 13, 32, 15, 5, 4, 1), (37, 18, 16, 5, 10, 2, 0),
        ):
            yield sf, df, w, h, si, di, padding, split, bottom, w, h, 16
    for name in ("gray16", "grayf32", "gbrp16", "rgba64", "rgb48", "p010"):
        for w, h in ((9, 3), (19, 8)):
            for direction in (0, 15):
                yield name + "le", name + "be", w, h, direction, direction, 16, 0, 0, w, h, 16, -1, -1, -1, 1


if __name__ == "__main__":
    main(__doc__, cases, corrected_slices=True, backed=True)
