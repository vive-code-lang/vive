"""Compare FFmpeg's matrix entries at the original native ABI, including overlapping operands."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe


def same_lane(x, y, kind):
    left, right = int(x, 16), int(y, 16)
    if left == right:
        return True
    lmag, rmag = left & 0x7fffffff, right & 0x7fffffff
    if lmag > 0x7f800000 and rmag > 0x7f800000:
        return True
    if kind == "singular" and lmag == rmag == 0x7f800000:
        return True
    # This stress matrix has subnormal entries and exact zero cofactors.
    # FFmpeg builds its matrix object with -fno-signed-zeros.
    return kind == "near-singular" and lmag == rmag == 0


def run(stock, vive, link, cc, folder):
    traces = []
    for name, build, abi in (("stock", stock, None), ("vive", vive, link)):
        exe = folder / name
        probe(build, exe, cc, abi, source=HERE / "probe.c")
        traces.append(subprocess.check_output([exe], text=True).splitlines())
    if len(traces[0]) != len(traces[1]):
        raise ValueError("different number of matrix results")
    failures, counts = {}, Counter()
    for expected, actual in zip(*traces):
        kind = expected.split()[0]
        counts[kind] += 1
        if expected == actual:
            continue
        a, b = expected.split(), actual.split()
        if a[:3] == b[:3] and len(a) == len(b) and all(same_lane(x, y, kind) for x, y in zip(a[3:], b[3:])):
            counts["zero_sign_rows" if kind == "near-singular" else "nonfinite_representation_rows"] += 1
        elif kind not in failures:
            failures[kind] = (expected, actual)
    if failures:
        raise ValueError("\n".join(f"{a}\n{b}" for a, b in failures.values()))
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for a in ("stock", "vive", "link"):
        p.add_argument("--" + a, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-sws-matrix-") as tmp:
        run(args.stock.resolve(), args.vive.resolve(), args.link.resolve(), args.cc, Path(tmp))
