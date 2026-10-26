"""Compare native heap append with public pop/push composition, Rust and C++."""
from functools import cache
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK
from bench.lifecycles import compare_lifecycles, comparison_args


@cache
def digest(kind, n, mode):
    ranks = sorted(((i * 2654435761 + 109) & (n - 1) for i in range(n)), reverse=True)
    h = 0
    for key in ranks[:16]:
        h = (h * 33 + key) & MASK
        if kind == "append_owners":
            h = (h * 33 + (key ^ 90)) & MASK
    return h


if __name__ == "__main__":
    args = comparison_args(__doc__)
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "std").symlink_to(args.previous_core.resolve() / "std", target_is_directory=True)
        client = root / "bench/heap-append"
        client.mkdir(parents=True)
        for file in ("workload.vive", "append_words.vive", "append_owners.vive"):
            shutil.copy2(HERE / file, client / file)
        shutil.copy2(HERE / "composed.vive", client / "append.vive")
        workloads = [(k, HERE, "controls", range(4), client / f"{k}.vive")
                     for k in ("append_words", "append_owners")]
        compare_lifecycles(args, CORE, workloads, digest, lambda k,n: n if k == "append_owners" else None,
                           comparison="composed")
