"""Check shared scans and consuming iteration against an independent bucket/ownership model."""
import argparse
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
digest = import_module("bench.derived-keys.check").digest
MASK = (1 << 64) - 1


def expected(n, start, steps, reserve, deny):
    calls = 0
    events = []
    h = 7

    def allocate():
        nonlocal calls
        token = calls
        calls += 1
        return None if token == deny else token

    def fold(x):
        nonlocal h
        h = (h * 33 + x) & MASK

    def enter(table, pair):
        x = pair[0][2]
        pos = digest([2, x, x ^ 90]) % len(table)
        while table[pos] is not None:
            pos = (pos + 1) % len(table)
        table[pos] = pair

    cap = 0
    while reserve > 3 * cap // 4:
        cap = max(8, 2 * cap)
    if cap and allocate() is None:
        return False, 0, calls, []
    table = [None] * cap
    for i in range(n):
        key_id = allocate()
        if key_id is None:
            break
        key = (key_id, 16, i)
        val_id = allocate()
        if val_id is None:
            events.append(key)
            break
        pair = (key, (val_id, 16, i + 32))
        if i == 3 * cap // 4:
            if allocate() is None:
                events.extend(reversed(pair))
                break
            cap = max(8, 2 * cap)
            grown = [None] * cap
            for resident in table:
                if resident is not None:
                    enter(grown, resident)
            table = grown
        enter(table, pair)
    for pair in table[start:]:
        if pair is not None:
            for v in pair:
                fold(v[2])
    residents = [pair for pair in table if pair is not None]
    for i, pair in enumerate(residents):
        if i == steps:
            fold(13)
        fold(len(residents) - i)
        for v in pair:
            fold(v[2])
        events.extend(pair)
    fold(11 if len(residents) == steps else 0)
    return True, h, calls, events


def cases():
    for n in (0, 1, 2, 5, 6, 7, 9, 11):
        for start, steps, reserve, deny in product(
                (0, 1, 4, 12, MASK), sorted({0, 1, n // 2, n, n + 1}),
                sorted({0, n, 24}), range(-1, 2 * n + 4)):
            yield n, start, steps, reserve, deny


def check_drop(tmp, sanitize):
    build = import_module("bench.borrowed-hash.check").build
    exe = build(tmp, HERE / "trace.vive", "iter_drop", sanitize)
    histories = [(n, steps, deny) for n in (0, 1, 5, 8, 11)
                 for steps in sorted({0, 1, n // 2, n, n + 1})
                 for deny in range(-1, 2 * n + 3)]
    data = "".join(f"{n} {steps} {deny}\n" for n, steps, deny in histories)
    rows = subprocess.check_output([exe], input=data, text=True).splitlines()
    for (n, steps, deny), row in zip(histories, rows, strict=True):
        ok, yielded, calls, *releases = row.split()
        requested = 2 * n + int(n > 0)
        count = min(requested, deny + 1) if deny >= 0 else requested
        owners = [(i, 16, (i - 1) // 2 + (0 if i % 2 else 32))
                  for i in range(1, count) if i != deny]
        assert int(ok) == (n == 0 or deny != 0) and int(calls) == count
        assert int(yielded) == min(steps, len(owners) // 2)
        assert sorted(tuple(map(int, x.split(","))) for x in releases) == owners
    return len(histories)


def rejects(tmp):
    sources = {
        "abandon": ("resource Pending id:word\nproc bad in i:HashMapIntoIter<word,Pending> ok - err -\n"
                    "  drop i\n  return ok\nend", "no implicit disposer"),
        "write_while_borrowed": ("proc bad in map:HashMap<word,word> pos:word ok = err =\n"
                    "  locals view:ref<HashMap<word,word>> k:ref<word> v:ref<word> iter:HashMapIntoIter<word,word>\n"
                    "  ref.local view map\n  call map_scan_next<word,word> view pos k v else miss\n"
                    "  call map_into_iter<word,word> map iter else refused\n  ref.word pos k\n"
                    "  fault\nrefused:\n  fault\nmiss:\n  fault\nend",
                    "live read span or reference"),
        "wrong_root": ("proc bad in a:ref<HashMap<word,word>> b:ref<HashMap<word,word>> pos:word"
                    " key?:ref<word>@b value?:ref<word>@b ok = key value err =\n"
                    "  call map_scan_next<word,word> a pos key value -> found miss\n"
                    "found:\n  return ok\nmiss:\n  return err\nend", "must derive from")
    }
    for name, (source, reason) in sources.items():
        p = tmp / (name + ".vive")
        library = "std.owned_map_core (HashMap, HashMapIntoIter, map_into_iter, map_scan_next)"
        p.write_text(f"import {library}\n" + source + "\n")
        r = subprocess.run([probe.BINS / "vive", "check", p], text=True, capture_output=True)
        assert r.returncode and reason in r.stdout + r.stderr, (name, r)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        rejects(tmp)
        total, refs = probe.check(HERE / "trace.vive", "iter_trace", cases(), expected, args.sanitize, tmp)
        drops = check_drop(tmp, args.sanitize)
        print(f"{total} map custody and {drops} partial-drop histories, {refs} reference cases and 3 static refusals passed")
