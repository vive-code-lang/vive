"""Compare native BGR row dispatch and public frames on one shared allocation."""
import argparse
from itertools import product
import json
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from frame_checks import matching_frames
from registered.check import probe


def cases():
    for w, h, layout in product((2, 7, 14, 16, 18, 31, 32, 34, 65, 96), (2, 4, 6, 8), range(6)):
        for signs, matrix in ((0,0), (7,0), (1,1), (5,2), (6,1), (2,2)):
            for alias, refuse in product((0, 1), repeat=2):
                yield 0, w, h, layout, signs, matrix, alias, refuse
        for api, signs in product((1, 2), (0, 1, 2, 5, 7)):
            yield api, w, h, layout, signs, 0, 0, 0
    # Refcounted planes expose the native two-row NEON tail on odd heights.
    for w, h, layout, signs in product((16, 18, 32, 34, 65), (1, 3, 5, 7), range(6), (0, 1, 2, 5, 7)):
        yield 2, w, h, layout, signs, 0, 0, 0


def partial_rows(stock, vive):
    dimensions = ((32, 1, 0), (32, 2, 1), (32, 3, 17), (34, 63, 31),
                  (34, 64, 32), (34, 65, 33), (48, 95, 47), (48, 97, 17))
    count = 0
    for cpu, signs, dims in product((0, 1), range(4), dimensions):
        args = [str(signs), *map(str, dims)]
        expected = subprocess.check_output([stock, str(cpu), "1", *args])
        actual = subprocess.check_output([vive, str(cpu), "0", *args])
        if actual != expected:
            raise ValueError(f"partial SIMD row differs for {dims}, signs {signs}, CPU {cpu}")
        count += 1
    return count


def check(stock, vive, link, cc):
    result = {"private_rows": 0, "legacy_slices": 0, "frames": 0, "forced_allocation_refusals": 0}
    with TemporaryDirectory(prefix="sws-bgr-ordered-") as tmp:
        a, b = (Path(tmp) / name for name in ("stock", "vive"))
        for dest, build, libraries in ((a, stock, None), (b, vive, link)):
            probe(build, dest, cc, libraries, HERE / "ordered_probe.c")
        for cpu, case, _ in matching_frames(a, b, cases):
            result[("private_rows", "legacy_slices", "frames")[case[0]]] += 1
            result["forced_allocation_refusals"] += case[-1]
        for dest, build, libraries in ((a, stock, None), (b, vive, link)):
            probe(build, dest, cc, libraries, HERE / "partial.c")
        result["partial_rows"] = partial_rows(a, b)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "vive", "link"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.vive.resolve(), args.link.resolve(), args.cc)))
