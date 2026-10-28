"""Measure checked split cursors on resident words and owning payloads."""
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
KINDS = ("split_word", "split_owner")
MODES = range(8)
MASK = 2**64 - 1
SEED = 809947


@cache
def expected(n, mode):
    lo, hi = 0, n
    calls, h = 0, 7
    limit = mode if mode < 2 else 4 if mode >= 6 else n + 1
    back = mode in (4, 5, 7)
    for piece in range(limit):
        left, right = lo, hi
        # Only bounded iterators give the last piece without probing.
        remainder = piece + 1 == limit and mode in (0, 1, 6, 7)
        if not remainder:
            while lo < hi:
                if back:
                    hi -= 1
                    index = hi
                else:
                    index = lo
                    lo += 1
                hit = index == 0 or mode != 2 and (calls & 7) == 7
                calls += 1
                if hit:
                    length = right - index - 1 if back else index - left
                    break
            else:
                remainder = True
        if remainder:
            length = right - left
        h = (33 * h + length) & MASK
        if remainder:
            break
        if mode == 5:
            back = not back
    return (33 * h + calls) & MASK


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    support = CORE / "bench/slice-match/query-only"
    runner.build(out, support, workload=HERE, kinds=KINDS)
    runner.check(out, workload=HERE, kinds=KINDS, modes=MODES, oracle=expected)
    if args.cpu is not None:
        cases = list(product(KINDS, runner.SIZES, MODES, runner.LAYOUTS))
        runner.measure(out, args.cpu, cases, lambda kind, n, mode: expected(n, mode),
                       175, modes=runner.ARMS, seed=SEED, name="split", per_arm_time=True)
        runner.write_ratios(out, "split")
