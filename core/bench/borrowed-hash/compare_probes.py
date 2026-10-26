"""Compare borrowed reads and write-heavy HashMap lifecycles with a previous Vive build."""
from functools import cache
from importlib import import_module
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.borrowed_lookup.oracle import digest as read_digest
from bench.lifecycles import compare_lifecycles, comparison_args

writes = import_module("bench.owned-collections.oracle")
WORKLOADS = (("borrowed_map", HERE, "controls", range(4)),
             ("map", HERE.parent / "owned-collections", "collections", range(2)))


@cache
def digest(kind, n, mode):
    return writes.digest(kind, n) if kind == "map" else read_digest(kind, n, mode)


def payload_count(kind, n):
    return writes.expected_payloads(kind, n) if kind == "map" else 3 * n


if __name__ == "__main__":
    args = comparison_args(__doc__)
    workloads = [(kind, here, controls, modes, args.previous_core / here.relative_to(CORE) / f"{kind}.vive")
                 for kind, here, controls, modes in WORKLOADS]
    compare_lifecycles(args, CORE, workloads, digest, payload_count)
