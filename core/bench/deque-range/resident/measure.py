"""Compare checked ranges and Rust VecDeque::range over prebuilt native rings."""
from functools import cache
from importlib import import_module
from itertools import product
from pathlib import Path
import argparse
import json
import re
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE))
runner = import_module("bench.slice-chunks.traversal.measure")
KINDS = ("range_word", "range_owner")
MODES = range(16)
MASK = 2**64 - 1


@cache
def expected(n, mode):
    if not n:
        return 7
    op = mode >> 1
    quarter = n // 4
    start, stop = {
        0: (quarter, quarter + 1), 1: (quarter, quarter), 2: (quarter, quarter + 1),
        3: (max(0, quarter - 4), min(n, max(0, quarter - 4) + 8)), 7: (0, n),
    }.get(op, (n // 8, n - n // 8))
    back = op == 5
    h = 7
    while start < stop:
        if back:
            stop -= 1
            i = stop
        else:
            i = start
            start += 1
        h = (33 * h + (0 if i < n // 2 else 1 if i == n // 2 else 2)) & MASK
        back ^= op == 6
    return h


def build(out):
    support = CORE / "bench/slice-match/query-only"
    source = HERE / "workload.vive"
    records = {}
    for kind in KINDS:
        sub = out / kind
        sub.mkdir(exist_ok=True)
        ops = {}
        for op, proc in [("MAKE", "make_" + kind.split("_")[1]), ("RELEASE", "release")]:
            ops[op] = runner.call("lean", "--run", support / "Worker.lean", source, kind, proc).strip()
        unit = runner.call(CORE / ".lake/build/bin/nativeC", "export", source, kind, "vive_" + kind)
        ring = re.search(rf"static inline (?:bool|int) {ops['MAKE']}\((vv_type_[0-9]+) \*restrict a0,", unit).group(1)
        (sub / "ring.h").write_text(f"#define RING {ring}\n" + "".join(f"#define {k} {v}\n" for k, v in ops.items()))
        records[kind] = dict(ring=ring, **ops)
    runner.build(out, support, workload=HERE, kinds=KINDS, fixture=HERE / "fixture.c")
    (out / "deque-bindings.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    build(out)
    runner.check(out, workload=HERE, kinds=KINDS, modes=MODES, oracle=expected)
    if args.cpu is not None:
        runner.measure(out, args.cpu, list(product(KINDS, runner.SIZES, MODES, runner.LAYOUTS)),
                       lambda _, n, m: expected(n, m), 175, modes=runner.ARMS, seed=809007, name="range")
        runner.write_ratios(out, "range")
