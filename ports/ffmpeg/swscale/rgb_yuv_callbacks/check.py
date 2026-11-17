"""Compare the public BGR24-to-YUV420P writer with pinned libswscale."""
from pathlib import Path
import platform
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from registered.check import run
from rgb2rgb.edge_checks import main


def cases():
    # Chroma padding is independent per destination in the public ABI. The
    # BGR24 writer itself takes the U pitch for both chroma planes.
    for dst in ("yuv420p", "yuva420p"):
        for w, h in ((2, 1), (8, 4), (14, 6), (16, 3), (18, 5), (32, 8), (34, 7)):
            for padding in (0, 11):
                signs = [(0, 0), (1, 15), (0, 9), (1, 6)]
                if h <= 4:
                    signs.append((1, 2))
                for si, di in signs:
                    slices = [(0, 0)]
                    if h > 2:
                        slices.append((2, 0))
                        if not h % 2:
                            slices.append((2, 1))
                    for split, bottom in slices:
                        yield "bgr24", dst, w, h, si, di, padding, split, bottom, w, h, 4
    # The callback uses the table installed on the context, including an
    # application-supplied tuple. Width 18 contains a vector prefix and tail.
    for matrix in ((1,), (5,), (9,), (117789, 138438, 13975, 34925)):
        for di in (0, 15):
            yield "bgr24", "yuv420p", 18, 5, 1, di, 11, 2, 0, 18, 5, 4, 1, 0, -1, 0, *matrix
    # These select FFmpeg's general pipeline: accurate rounding, other
    # packed/planar formats, odd widths and full-range output.
    for sf, df, width, flags, target_range in (
            ("bgr24", "yuv420p", 17, 4, 0),
            ("rgb24", "yuv420p", 18, 4, 0),
            ("bgr24", "yuv422p", 18, 4, 0),
            ("bgr24", "yuv420p", 18, 4 | 0x40000, 0),
            ("bgr24", "yuv420p", 18, 4, 1)):
        yield sf, df, width, 6, 1, 0, 11, 2, 0, width, 6, flags, 1, target_range


def verify(stock, vive):
    result = run(stock, vive, cases, backed=True)
    def raw_cases():
        for case in cases():
            width, height = case[2:4]
            signs = case[5]
            # Unbacked raw V uses its own pitch once native's U-relative
            # address leaves V. The protected plane fixture checks this case.
            if height > 2 and ((signs >> 1) ^ (signs >> 2)) & 1:
                continue
            if platform.machine() not in ("arm64", "aarch64") or width < 16 or height % 2 == 0:
                yield case
    result["raw_frames"] = run(stock, vive, raw_cases)["frames"]
    return result


if __name__ == "__main__":
    main(__doc__, "bgr", verify)
