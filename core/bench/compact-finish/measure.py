"""Compare checked vector compaction with the earlier native finish, Rust Vec and C++ vector."""
from functools import cache
from importlib import import_module
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK
from bench.lifecycles import compare_lifecycles, comparison_args

dedup = import_module("bench.vector-dedup.measure")


@cache
def digest(kind, n, mode):
    if kind.startswith("dedup_"):
        return dedup.digest(kind, n, mode)
    cut = n if mode == 3 else n // 4 * mode
    h = n - cut
    for i in reversed(range(cut, n)):
        h = (h * 33 + i) & MASK
        if kind == "finish_owners":
            h = (h * 33 + (i ^ 90)) & MASK
    return h


if __name__ == "__main__":
    args = comparison_args(__doc__)
    old = args.previous_core.resolve()
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "std").mkdir()
        (root / "std/compaction.vive").write_text(
            "proc compact_finish<T> in cur:compact<T> vec?:buffer<T> ok vec err vec\n"
            "  compact.finish vec cur\n  return ok\nend\n")
        client = root / "bench/compact-finish"
        client.mkdir(parents=True)
        # The previous compiler reads the original file imports from the measured client.
        revision = "64a3b7d36831e3ad85fdfc27898e0bdde996274b"
        for name in ("workload.vive", "finish_words.vive", "finish_owners.vive"):
            original = f"{revision}:core/bench/compact-finish/{name}"
            (client / name).write_bytes(subprocess.check_output(["git", "show", original], cwd=HERE))
        workloads = [(kind, HERE, "controls", range(4), client / f"{kind}.vive")
                     for kind in ("finish_words", "finish_owners")]
        for kind in ("dedup_words", "dedup_owners"):
            workloads.append((kind, HERE.parent / "vector-dedup", "controls", range(4),
                              old / "bench/vector-dedup" / f"{kind}.vive"))
        compare_lifecycles(args, CORE, workloads, digest,
                           lambda kind, n: n if kind.endswith("owners") else None)
