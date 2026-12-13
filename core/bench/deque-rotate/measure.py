"""Compare public deque rotations, prior single-item operations, Rust VecDeque and C++ deque."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK
from bench.lifecycles import compare_lifecycles, comparison_args


@cache
def digest(kind, n, mode):
    half = n // 2
    ordered = [*reversed(range(half)), *range(half, n)]
    cut = n - n // 4 if mode & 1 else n // 4
    h = 0
    for x in ordered[cut:] + ordered[:cut]:
        h = (h * 33 + x) & MASK
        if kind == "rotate_owners":
            h = (h * 33 + (x ^ 90)) & MASK
    return h


if __name__ == "__main__":
    args = comparison_args(__doc__)
    workloads = [(kind, HERE, "controls", range(4), HERE / "composed.vive")
                 for kind in ("rotate_words", "rotate_owners")]
    compare_lifecycles(args, CORE, workloads, digest, lambda kind, n: n if kind == "rotate_owners" else 0,
                       comparison="composed")
