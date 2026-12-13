"""Measure wrapped VecDeque swap and removal against Rust on words and owning elements."""
from functools import cache
import os
from pathlib import Path
import sys
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = 2**64 - 1


@cache
def model(n, mode):
    if n == 0:
        return 7, 0
    quarter = n // 4
    ring = list(range(quarter, 0, -1)) + list(range(quarter + 1, n + 1))
    head = 0
    if mode:
        for i in range(n):
            pos = (13 * i + 7) & (n - 1)
            if mode in (1, 2):
                target = (head + pos) % n
                other = (head + (n - 1 - pos if mode == 1 else pos)) % n
                ring[target], ring[other] = ring[other], ring[target]
            elif mode != 7:
                back = mode == 4 or mode >= 5 and bool(i & 1)
                edge = (head + (n - 1 if back else 0)) % n
                target = edge if mode == 6 else (head + pos) % n
                ring[target], ring[edge] = ring[edge], ring[target]
                head = (head - 1 if back else head + 1) % n
    h = 7
    for i in range(n):
        h = (33 * h + ring[(head + i) % n]) & MASK
    return h, n


if __name__ == "__main__":
    # Only the staged provider can open the ring. It passes the historical
    # exchange and both current removals to the same typed workload.
    with TemporaryDirectory() as tmp:
        staging = Path(tmp)
        library = shutil.copytree(HERE.parents[1] / "std", staging / "core/std")
        shutil.copyfile(HERE / "workload.vive", library / "workload.vive")
        provider = library / "owned_deque.vive"
        with provider.open("a") as module:
            module.write("\n" + (HERE / "full-swap-control.vive.inc").read_text())
        (staging / "workload.vive").symlink_to(provider)
        shutil.copyfile(HERE / "clock.rs", staging / "clock.rs")
        os.environ["VIVE_LIBRARY_ROOT"] = tmp
        compare(staging, {"swap_word": False, "swap_owner": True}, range(8), model, "swap", 808777, __doc__)
