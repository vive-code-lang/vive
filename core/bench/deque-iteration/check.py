"""Check logical endpoint order and physical ownership of a moved ring."""
import argparse
from collections import deque
from importlib import import_module
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
probe = import_module("bench.deque-gap.check")


def fold(h, x):
    return (33 * h + x) & probe.MASK


def capacity(n):
    return 1 << (n - 1).bit_length() if n else 0


def expected(n, turns, plan, mode, deny):
    requested = n + 3 if mode < 2 else n if mode < 4 else 2
    cap = capacity(requested)
    calls, events, q = int(cap != 0), [], deque()
    if calls and deny == 0:
        return False, 0, calls, events

    def push(i):
        nonlocal calls, cap
        token = calls
        calls += 1
        if token == deny:
            return False
        item = (token, 16, i)
        if len(q) == cap:
            growth = calls
            calls += 1
            if growth == deny:
                events.append(item)
                return False
            cap = 2 * cap if cap else 4
        q.append(item)
        return True

    if not all(push(i) for i in range(n)):
        return False, 0, calls, [*events, *reversed(q)]
    q.rotate(-turns)
    if not push(n):
        return False, 0, calls, [*events, *reversed(q)]

    def settle(h, item):
        events.append(item)
        i = item[2]
        return fold(fold(fold(h, i), i), i ^ 90)

    steps, sides = plan & 31, plan >> 5
    h = 7
    for _ in range(steps):
        h = fold(h, len(q))
        if q:
            h = settle(h, q.pop() if sides & 1 else q.popleft())
        else:
            h = fold(h, 255)
        sides >>= 1
    h = fold(h, len(q))
    if mode & 1:
        while q:
            h = settle(h, q.popleft())
    else:
        h = fold(h, cap)
        while q:
            h = settle(h, q.pop())
    return True, h, calls, events


def disposable(n, turns, plan, mode, deny):
    cap, calls = capacity(n + 3), 1
    if deny == 0:
        return False, 0, 1, []
    cells = [None] * cap
    head, live, events = 0, 0, []
    for i in range(n):
        calls += 1
        if calls - 1 == deny:
            return False, 0, calls, [x for x in reversed(cells) if x is not None]
        cells[i] = (calls - 1, 16, i)
        live += 1
    if live:
        for _ in range(turns):
            item = cells[head]
            cells[head] = None
            head = (head + 1) % cap
            cells[(head + live - 1) % cap] = item
    h, sides = 13, plan >> 5
    for _ in range(plan & 31):
        if live:
            pos = (head + live - 1) % cap if sides & 1 else head
            if not sides & 1:
                head = (head + 1) % cap
            live -= 1
            item = cells[pos]
            cells[pos] = None
            events.append(item)
            h = fold(h, item[2])
        else:
            h = fold(h, 255)
        sides >>= 1
    h = fold(h, live)
    events.extend(x for x in reversed(cells) if x is not None)
    return True, h, calls, events


def cases(implicit):
    for n in (0, 1, 2, 3, 4, 5, 8, 9, 13):
        turns = sorted({0, 1, n, 2 * n + 1})
        modes = range(2 if implicit else 6)
        steps = sorted({0, 1, 2, n // 2, n, n + 3})
        for turn, mode, count in product(turns, modes, steps):
            for sides in (0, (1 << count) - 1, 0xAAAA, 0x5555, 0x1BE4):
                yield n, turn, count | (sides << 5), mode, -1
        for mode, deny in product(modes, range(n + 8)):
            yield n, n + 1, n | (0xAAAA << 5), mode, deny


def rejects(tmp):
    prefix = "import std.deque_into_iter (DequeIntoIter, deque_into_iter, deque_into_next_back), std.deque_storage (Deque)\n"
    programs = [
        ("loan", "proc bad in q:Deque<word> ok = err =\n  locals v:ref<Deque<word>> it:DequeIntoIter<word>\n"
         "  ref.local v q\n  call deque_into_iter<word> q it else absent\n  drop v\n  drop it\n"
         "  fault\nabsent:\n  fault\nend", "live read span or reference"),
        ("occupied", "proc bad in it:DequeIntoIter<owner> item:owner ok = err =\n"
         "  call deque_into_next_back<owner> it item else empty\n  return ok\nempty:\n  return err\nend", "vacant"),
        ("pending", "resource P data:owner\nproc bad in it:DequeIntoIter<P> ok - err -\n"
         "  drop it\n  return ok\nend", "no implicit disposer"),
    ]
    for name, source, reason in programs:
        path = tmp / (name + ".vive")
        path.write_text(prefix + source + "\n")
        p = subprocess.run([probe.BINS / "vive", "check", path], capture_output=True, text=True)
        assert p.returncode and reason in p.stdout + p.stderr, (name, p)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        rejects(tmp)
        for name, model, implicit in (("deque_trace", expected, False), ("dispose_trace", disposable, True)):
            n, refs = probe.check(HERE / "trace.vive", name, cases(implicit), model, opts.sanitize, tmp)
            print(f"{name}: {n} custody histories and {refs} Reference outcomes")
    print("Three invalid ownership uses rejected")
