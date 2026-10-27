"""Check double-ended consumption against an independent model of owned endpoints."""
import argparse
from collections import deque
from importlib import import_module
from itertools import product
import os
from pathlib import Path
import sys
import tempfile
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
probe = import_module("bench.deque-gap.check")


def fold(h, x):
    return (33 * h + x) & probe.MASK


def expected(raw, n, steps, pattern, mode, deny):
    if deny == 0:
        return False, 0, 1, []
    unread = deque()
    events = []
    calls = 1
    for i in range(n):
        calls += 1
        if deny == calls - 1:
            return False, 0, calls, list(reversed(unread))
        unread.append((calls - 1, 16, i))

    def settle(h, item):
        events.append(item)
        return fold(fold(h, item[2]), item[2] ^ 90)

    if raw:
        kept, holes, h = [], 0, 13
        for _ in range(steps):
            code = pattern & 3
            pattern >>= 2
            if not unread:
                h = fold(h, 255)
                continue
            if code & 1:
                item = unread.pop()
            else:
                item = unread.popleft()
                holes += 1
            if code >= 2 and holes:
                kept.append(item)
                holes -= 1
            else:
                h = settle(h, item)
        h = fold(h, kept[-1][2] if kept else 254)
        if mode:
            h = fold(h, 1 if holes == 0 or not unread else 2)
        h = fold(h, n + 3)
        for item in reversed([*kept, *unread]):
            h = settle(h, item)
    else:
        h = 7
        for _ in range(steps):
            h = fold(h, len(unread))
            if unread:
                h = settle(h, unread.pop() if pattern & 1 else unread.popleft())
            else:
                h = fold(h, 255)
            pattern >>= 1
        h = fold(h, len(unread))
        if mode:
            for item in unread:
                h = settle(h, item)
        else:
            h = fold(fold(h, n + 3), len(unread))
            for item in reversed(unread):
                h = settle(h, item)
    return True, h, calls, events


def cases(raw):
    bits = 2 if raw else 1
    for n in (0, 1, 2, 3, 5, 8, 17):
        for steps in sorted({0, 1, 2, 3, n, n + 2}):
            for pattern in sorted({*range(1 << (bits * min(steps, 3))), probe.MASK,
                                   0x55555555, 0xAAAAAAAA, 0x1BE41BE4}):
                for mode in (0, 1):
                    yield n, steps, pattern, mode, -1
        for deny, mode in product(range(n + 2), (0, 1)):
            yield n, n + 1, 0xE4E4E4, mode, deny


def rejections(tmp):
    prefix = f'import {os.path.relpath(CORE / "std/vector_into_iter.vive", tmp)}\n'
    programs = [
        ("loan", "proc bad in c:compact<word> ok = err =\n  locals view:ref<word> item:word\n"
         "  compact.last view c else absent\n  compact.next_back c item else absent\n"
         "  drop view\n  return ok\nabsent:\n  return err\nend", "live read span or reference"),
        ("occupied", "proc bad in c:compact<owner> item:owner ok = err =\n"
         "  compact.next_back c item else absent\n  return ok\nabsent:\n  return err\nend", "vacant"),
        ("pending", "resource Pending data:owner\nproc bad in iter:VectorIntoIter<Pending> ok - err -\n"
         "  drop iter\n  return ok\nend", "no implicit disposer"),
    ]
    for name, source, reason in programs:
        path = tmp / (name + ".vive")
        path.write_text(prefix + source + "\n")
        result = subprocess.run([probe.BINS / "vive", "check", path], capture_output=True, text=True)
        assert result.returncode and reason in result.stdout + result.stderr, (name, result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        rejections(tmp)
        for proc, raw in (("iterator_trace", False), ("compact_trace", True)):
            count, refs = probe.check(HERE / "trace.vive", proc, cases(raw),
                                      lambda *args: expected(raw, *args), args.sanitize, tmp)
            print(f"{proc}: {count} custody histories and {refs} Reference outcomes")
    print("Three checked ownership violations rejected")
