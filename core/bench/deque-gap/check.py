"""Check sparse growth, wrapped deques and resource custody against independent physical histories."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE / ".lake/build/bin"
MASK = (1 << 64) - 1


def sparse_cases():
    for cap in range(7):
        for mask, cut, next_cap in product(range(1 << cap), (*range(cap + 2), MASK),
                                           sorted({0, cap, cap + 1, cap + 3, 2 * cap, MASK})):
            for deny in range(-1, 3 + mask.bit_count()):
                yield cap, next_cap, cut, mask, deny


def ring_cases():
    for cap in (*range(9),16):
        for steps, front, retry, deny in product(range(2 * cap + 2), range(2), range(2), range(-1, cap + 5)):
            yield cap, steps, front, retry, deny


def sparse(cap, target, cut, mask, deny, stop_at_hole=False):
    attempts = int(cap != 0)
    if cap and deny == 0:
        return False, 0, attempts, []
    cells = [None] * cap
    for i in range(cap):
        if mask & (1 << i):
            a = attempts
            attempts += 1
            if a == deny:
                return False, 0, attempts, [x for x in reversed(cells) if x is not None]
            cells[i] = (a, 8, i + 10)
    success = cut <= cap
    if success and target > cap:
        if target == MASK:
            success = False
        else:
            success = attempts != deny
            attempts += 1
        if success:
            width = target - cap
            if stop_at_hole:
                cells.extend([None] * width)
                for i in reversed(range(cut, cap)):
                    if cells[i] is None:
                        success = False
                        break
                    cells[i + width], cells[i] = cells[i], None
            else:
                cells[cut:cut] = [None] * width
    h = 17 if success else 31
    for value in cells:
        h = (33 * h + (value[2] if value else 0)) & MASK
    return True, h, attempts, [x for x in cells if x is not None]


def ring(n, steps, front, retry, deny):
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
    if queue:
        r = steps % n
        queue = queue[r:] + queue[:r]
    a = attempts
    attempts += 1
    if a == deny:
        return False, 0, attempts, queue
    item = (a, 16, n + 70)
    held = False
    if n == 0 or not n & (n - 1):
        held = attempts == deny
        attempts += 1
        if held and retry:
            attempts += 1
    if held and not retry:
        events = [item, *queue]
    else:
        events = [item, *queue] if front else [*queue, item]
    h = 11 if held else 7
    for _, _, i in events:
        h = ((h * 33 + i) * 33 + (i ^ 90)) & MASK
    return True, h, attempts, events


def rejects(tmp):
    prefix = ''.join(f'import {os.path.relpath(CORE / "std" / name, tmp)}\n'
                     for name in ("owned_deque.vive", "sparse_gap.vive"))
    cases = (
        ("held", "proc bad in slots:slots<word> ok = err =\n  locals ref:ref<word> next:word cut:word\n"
         "  slots.borrow ref slots 0 else miss\n  set next 8\n  set cut 1\n  call reserve_gap<word> slots next cut else bad\n"
         "bad:\n  drop ref\n  fault\nmiss:\n  fault\nend", "live read span or reference"),
        ("pending", "resource Pending x:word\nproc bad in q:Deque<Pending> ok - err -\n"
         "  drop q\n  return ok\nend", "no implicit disposer"),
    )
    for name, text, reason in cases:
        p = tmp / f"{name}.vive"
        p.write_text(prefix + text)
        result = subprocess.run([BINS / "vive", "check", p], capture_output=True, text=True)
        assert result.returncode and reason in result.stderr + result.stdout, (name, result)


def check(source, proc, cases, expected, sanitize, tmp):
    (tmp / "unit.c").write_bytes(subprocess.check_output([BINS / "nativeC", "export", source, proc, "vive_probe"]))
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"] if sanitize else []
    exe = tmp / "run"
    subprocess.run([os.environ.get("CC", "cc"), "-O2", *flags, "-I", CORE / "runtime", "-I", tmp,
                    HERE / "audit.c", "-o", exe], check=True)
    cases = list(cases)
    raw = "".join(" ".join(map(str, row)) + "\n" for row in cases)
    results = subprocess.check_output([exe], input=raw, text=True).splitlines()
    refs = 0
    for i, (args, row) in enumerate(zip(cases, results, strict=True)):
        ok, h, calls, events = expected(*args)
        a, b, c, *tokens = row.split()
        trace = [tuple(map(int, entry.split(","))) for entry in tokens]
        assert (int(a), int(b), int(c), trace) == (ok, h, calls, events), (proc, args, row, events)
        if i % max(1, len(cases) // 50) == 0:
            opts = ["--deny-allocation", str(args[-1])] if args[-1] >= 0 else []
            ref = json.loads(subprocess.check_output([BINS / "nativeC", "reference", source, proc,
                                                      *map(str, args[:-1]), *opts]))
            assert ref == {"status": "ok" if ok else "err", "result": h if ok else None}, (args, ref)
            refs += 1
    return len(cases), refs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    sanitize = parser.parse_args().sanitize
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d).resolve()
        rejects(tmp)
        a, ar = check(HERE / "sparse.vive", "gap_trace", sparse_cases(), sparse, sanitize, tmp)
        b, br = check(HERE / "pending.vive", "ring_trace", ring_cases(), ring, sanitize, tmp)
        # Changing the outcome of an empty move makes partial relocation observable.
        # Reuse the same public client so the allocator and custody checks stay identical.
        near = tmp / "partial.vive"
        client = (HERE / "sparse.vive").read_text().replace(
            "../../std/sparse_gap.vive", os.path.relpath(HERE / "stop_at_hole.vive", tmp))
        near.write_text(client.replace("reserve_gap<owner>", "stop_at_hole<owner>"))
        cases = [(4, target, cut, mask, -1) for target, cut, mask in
                 product((4, 5, 7), (0, 2, 4, 5), (0, 8, 10, 15))]
        c, cr = check(near, "gap_trace", cases, lambda *args: sparse(*args, stop_at_hole=True), sanitize, tmp)
    print(f"{a} sparse gap and {b} wrapped resource histories, {c} early-stop histories, {ar + br + cr} reference runs, "
          "and two rejected ownership violations passed")
