"""Measure slice::Iter traversal and skip on resident words and owning elements."""
import argparse
from functools import cache
from importlib import import_module
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE))
runner = import_module("bench.slice-chunks.traversal.measure")

KINDS = ("iter_word", "iter_owner")
MODES = range(8)
MASK = 2**64 - 1


@cache
def expected(n, mode):
    def read(h, i):
        code = 0 if i < n // 2 else 1 if i == n // 2 else 2
        return (33 * h + code) & MASK

    if n == 0:
        return 7
    if mode == 0:
        return read(7, 0)
    if mode == 6:
        return (33 * read(7, n // 4) + n) & MASK
    if mode == 7:
        return 7 * 33

    h = 7
    lo, hi = 0, n
    skip = {4: 3, 5: 31}.get(mode, 0)
    back = mode in (2, 5)
    while hi - lo > skip:
        if back:
            hi -= skip + 1
            i = hi
        else:
            i = lo + skip
            lo = i + 1
        h = read(h, i)
        if mode == 3:
            back = not back
    return h


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    runner.build(out, CORE / "bench/slice-match/query-only", workload=HERE, kinds=KINDS)
    runner.check(out, workload=HERE, kinds=KINDS, modes=MODES, oracle=expected)
    if args.cpu is not None:
        runner.measure(out, args.cpu, list(product(KINDS, runner.SIZES, MODES, runner.LAYOUTS)),
                       lambda k, n, m: expected(n, m), 175, modes=runner.ARMS, seed=808751, name="iter")
        runner.write_ratios(out, "iter")
