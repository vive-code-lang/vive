"""Compare MPEG and full-range frame conversion at each working precision."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from swscale.registered.check import main


def cases():
    pairs = (("gray", "gray"), ("gray16le", "gray16be"),
             ("yuv420p", "yuv444p"), ("yuv444p", "yuv422p10be"),
             ("yuv422p12le", "yuv420p9be"), ("yuv420p10be", "yuv444p14le"),
             ("yuv420p", "yuv444p16be"), ("yuv444p16le", "yuv422p16le"))
    for src, dst in pairs:
        for w, h, dw, dh in ((17, 11, 17, 11), (34, 18, 57, 27), (67, 32, 13, 9)):
            for si, di, split in ((0, 0, 0), (15, 0, 2), (5, 10, 0)):
                for flag in (1, 2, 4, 512):
                    for source_range, target_range in ((0, 1), (1, 0)):
                        yield src, dst, w, h, si, di, 32, split, 0, dw, dh, flag, source_range, target_range


if __name__ == "__main__":
    main(__doc__, cases)
