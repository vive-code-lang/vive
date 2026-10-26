"""Measure wrapped and ordinary growing deque lifecycles against a previous Vive build, Rust and C++."""
from collections import deque
from functools import cache
from importlib import import_module
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK
from bench.lifecycles import compare_lifecycles, comparison_args

legacy = import_module("bench.owned-collections.oracle")


@cache
def digest(kind, n, mode):
    if kind == "deque":
        return legacy.digest(kind, n)
    q = deque(range(n))
    q.rotate(-(n // 4 * mode))
    q.append(n)
    h = 0
    for i in range(n + 1):
        x = q.pop() if i & 1 else q.popleft()
        h = (33 * h + x) & MASK
        if kind == "wrap_owners":
            h = (33 * h + (x ^ 90)) & MASK
    return h


def payload_count(kind, n):
    if kind == "wrap_words":
        return None
    return n + 1 if kind == "wrap_owners" else legacy.expected_payloads(kind, n)


if __name__ == "__main__":
    args = comparison_args(__doc__)
    old = args.previous_core.resolve()
    # The dedicated wrapped clients first appeared with this benchmark.
    # Compile those same clients against the previous standard library.
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "std").symlink_to(old / "std", target_is_directory=True)
        client = root / "bench/deque-gap"
        client.mkdir(parents=True)
        for source in HERE.glob("wrap*.vive"):
            shutil.copy2(source, client / source.name)
        workloads = [(kind, HERE, "controls", range(4), client / f"{kind}.vive")
                     for kind in ("wrap_words", "wrap_owners")]
        workloads.append(("deque", HERE.parent / "owned-collections", "collections", (0,),
                          old / "bench/owned-collections/deque.vive"))
        compare_lifecycles(args, CORE, workloads, digest, payload_count)
