"""Compare the exported coordinates with integer H.266 geometry on both component axes."""
from ctypes import CDLL, POINTER, byref, c_bool, c_int64, c_uint64
from itertools import product
import subprocess


def check_geometry(link, work, cc):
    shared = work / "geometry.so"
    with_archive = work / "geometry-objects"
    with_archive.mkdir()
    subprocess.run(["ar", "x", link / "libvive_vvc_resampling.a"], cwd=with_archive, check=True)
    subprocess.run([cc, "-shared", *sorted(with_archive.glob("*.o")), "-o", shared], check=True)
    lib = CDLL(str(shared))

    def worker(name, inputs, outputs):
        fun = getattr(lib, "vive_vpr_" + name)
        fun.argtypes = [c_uint64] * inputs + [POINTER(c_uint64)] * outputs
        fun.restype = c_bool

        def call(*args):
            words = [c_uint64() for _ in range(outputs)]
            if fun(*args, *(byref(x) for x in words)):
                return tuple(c_int64(x.value).value for x in words)
            return None

        return call

    window = worker("window", 4, 3)
    ratio = worker("ratio", 7, 1)
    position = worker("position", 8, 2)
    for width, left, right, subsampling in (
        (4608, -32780, 20, 1), (6144, 0, -51000, 0), (127, 3, -4, 1), (64, 7, 5, 0)
    ):
        a, b = left * (2 ** subsampling), right * (2 ** subsampling)
        assert window(width, left, right, subsampling) == (a, b, width - a - b)

    def scale(scaled, current, reference, coded, ref_coded, limit, minimum):
        if not scaled:
            return (16384,) if coded == ref_coded else None
        if min(current, reference) <= 0 or reference > current * 2 or current > reference * 8:
            return None
        if reference * (coded - max(8, minimum)) > current * limit:
            return None
        return ((16384 * reference + current // 2) // current,)

    limits = (
        (0, 1, 1, 1920, 1920, 1920, 8), (0, 1, 1, 1280, 1920, 1920, 8),
        (1, 200000, 211000, 24000, 12000, 26000, 8),
        (1, 200000, 220000, 24000, 12000, 26000, 8),
        (1, 64, 128, 128, 128, 240, 8), (1, 64, 129, 128, 128, 240, 8),
        (1, 512, 64, 512, 64, 512, 8), (1, 513, 64, 512, 64, 512, 8),
        (1, -5, 2, 128, 128, 128, 8), (1, 5, 0, 128, 128, 128, 8),
    )
    for values in limits:
        assert ratio(*values) == scale(*values), values

    count = 0
    for shifts in ((1, 1), (1, 0), (0, 0)):  # 4:2:0, 4:2:2, 4:4:4
        for axis, chroma, collocated in product((0, 1), repeat=3):
            sub = shifts[axis] if chroma else 0
            for block, cur, ref, mv, q14 in (
                (6144, 0, 0, 0, 24576), (8, -32780, -32760, -17, 16384),
                (1, 2, -7, -63, 10001), (0, 4, 7, -1, 24576), (253, -9, 6, 113, 26129)
            ):
                unit = 2 ** sub
                signal = (16 * (block - cur) * unit + mv) * q14
                if chroma and not collocated:
                    signal += 8 * (q14 - 16384)
                denom = 256 * unit
                nearest = (2 * abs(signal) + denom) // (2 * denom)
                phase = (-nearest if signal < 0 else nearest) + ref * 1024 + (16 if chroma else 32)
                expected = (phase, (q14 + 8) // 16)
                actual = position(block, cur * unit, ref * unit, mv, q14, sub, chroma, collocated)
                assert actual == expected, (shifts, axis, chroma, collocated, block, cur, ref, mv, q14, actual, expected)
                count += 1
    print(f"{count} component positions across 4:2:0/4:2:2/4:4:4, {len(limits)} ratio cases and four signed windows match")
