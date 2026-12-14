"""Replay deque rotations with full, spare and wrapped resource-owning rings."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import BINS, HERE, MASK, check


def cases():
    for n in (*range(10), 15, 16):
        for steps, count, reverse, deny in product(
                range(2 * n + 1), (*range(n + 2), MASK), range(2), sorted({-1, 0, n // 2, n, n + 1})):
            yield n, steps, count, reverse, deny

    # One vacant slot permits overlap. A larger gap separates the pieces.
    for n in (31, 33):
        for steps, count, reverse in product((0, 6, n - 5), (11, 12, n // 2, n - 12), range(2)):
            yield n, steps, count, reverse, -1


def expected(n, steps, count, reverse, deny):
    calls = int(n != 0)
    if n and deny == 0:
        return False, 0, calls, []
    queue = []
    for i in range(n):
        token = calls
        calls += 1
        if deny == token:
            return False, 0, calls, queue
        queue.append((token, 16, i))
    h = 7 if count <= n else 11
    if n:
        offset = steps
        if count <= n:
            offset += -count if reverse else count
        offset %= n
        queue = queue[offset:] + queue[:offset]
    for _, _, i in queue:
        h = ((h * 33 + i) * 33 + (i ^ 90)) & MASK
    return True, h, calls, queue


def reject_live_borrow(tmp):
    source = tmp / "borrow.vive"
    source.write_text("""import std.owned_deque (Deque, deque_front, deque_rotate_left)
fn bad edit q:Deque<word> count:word
  using item := deque_front(&q)?
  deque_rotate_left(edit q, count)?
""")
    result = subprocess.run([BINS / "vive", "check", source], capture_output=True, text=True)
    assert result.returncode and "live read span or reference" in result.stderr + result.stdout, result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d).resolve()
        reject_live_borrow(tmp)
        total, refs = check(HERE / "pending.vive", "ring_rotate", cases(), expected, args.sanitize, tmp)
        print(f"{total} rotation custody histories and {refs} reference cases passed")
