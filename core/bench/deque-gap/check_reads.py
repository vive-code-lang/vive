"""Check simultaneous borrowed deque ends and indexing through wrap, growth and refused pushes."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import BINS, HERE, MASK, check


def cases():
    for n in range(9):
        for turns, index, front, deny in product(sorted({0, 1, n // 2, n + 2}),
                                                  (*range(n + 2), MASK),
                                                  range(2), range(-1, n + 4)):
            yield n, turns, index, front, deny


def fold(h, *values):
    for x in values:
        h = (h * 33 + x) & MASK
    return h


def observe(h, queue, index):
    h = fold(h, len(queue))
    if not queue:
        return fold(h, 251)
    for item in (queue[0], queue[-1]):
        h = fold(h, item[2], item[2] ^ 90)
    if index >= len(queue):
        return fold(h, 255)
    x = queue[index][2]
    return fold(h, x, x ^ 90)


def expected(n, turns, index, front, deny):
    attempts = int(n != 0)
    if n and deny == 0:
        return False, 0, attempts, []
    queue = []
    for i in range(n):
        a = attempts
        attempts += 1
        if a == deny:
            return False, 0, attempts, queue
        queue.append((a, 16, i))
    if n:
        split = turns % n
        queue = queue[split:] + queue[:split]
    h = observe(7, queue, index)
    a = attempts
    attempts += 1
    if a == deny:
        return False, 0, attempts, queue
    item = (a, 16, n + 70)
    held = False
    if n == 0 or not n & (n - 1):
        held = attempts == deny
        attempts += 1
    if held:
        h = observe(fold(h, 11), queue, index)
        events = [item, *queue]
    else:
        queue = [item, *queue] if front else [*queue, item]
        h = observe(fold(h, 1), queue, index)
        events = queue
    for _, _, i in events:
        h = fold(h, i, i ^ 90)
    return True, h, attempts, events


def rejects(tmp):
    procs = (
        ("wrong_deque", "owned_deque (Deque, deque_front)",
         "proc bad in a:ref<Deque<word>> b:ref<Deque<word>> item?:ref<word>@b ok a b item err a b\n"
         "  call deque_front<word> a item else miss\n  return ok\nmiss:\n  return err\nend", "must derive from"),
        ("held_cursor", "linked_list (ListCursor, list_cursor_current, list_cursor_step)",
         "proc bad in cur:ListCursor<word> dir:word ok = err =\n"
         "  locals src:ref<ListCursor<word>> item:ref<word>\n  ref.local src cur\n"
         "  call list_cursor_current<word> src item else miss\n"
         "  drop src\n  call list_cursor_step<word> cur dir -> bad bad\nbad:\n  drop item\n  fault\nmiss:\n  fault\nend",
         "live read span or reference"),
    )
    for name, lib, body, reason in procs:
        path = tmp / f"{name}.vive"
        path.write_text(f'import std.{lib}\n{body}\n')
        r = subprocess.run([BINS / "vive", "check", path], capture_output=True, text=True)
        assert r.returncode and reason in r.stderr + r.stdout, (name, r)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d).resolve()
        rejects(tmp)
        total, refs = check(HERE / "pending.vive", "ring_reads", cases(), expected, args.sanitize, tmp)
    print(f"{total} wrapped, post-growth and refused-growth deque read histories, {refs} reference cases "
          "and two loan rejections passed")
