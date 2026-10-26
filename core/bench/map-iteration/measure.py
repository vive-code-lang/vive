"""Compare shared and consuming HashMap iteration with keyed visits, Rust and C++."""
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
word_hash = import_module("bench.derived-keys.check").digest


@cache
def digest(kind, n, mode):
    total = 0
    for i in range(n):
        key = (i * 2654435761 + 109) & MASK
        value = word_hash([2, i, i ^ 90] if kind == "iter_owners" else [i])
        total = (total + (key + 1) * value) & MASK
    return total


if __name__ == "__main__":
    args = comparison_args(__doc__)
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "std").symlink_to(args.previous_core.resolve() / "std", target_is_directory=True)
        client = root / "bench/map-iteration"
        client.mkdir(parents=True)
        for name in ("fold.vive", "workload.vive", "iter_words.vive", "iter_owners.vive"):
            shutil.copy2(HERE / name, client / name)
        shutil.copy2(HERE / "keyed.vive", client / "method.vive")
        workloads = [(kind, HERE, "controls", range(4), client / f"{kind}.vive")
                     for kind in ("iter_words", "iter_owners")]
        compare_lifecycles(args, CORE, workloads, digest, lambda k, n: n if k == "iter_owners" else None,
                           comparison="keyed")
