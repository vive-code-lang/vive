"""Compare wrapped swaps with Rust, verify physical custody, and exercise sparse refusal."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "probe.vive"
MASK = 2**64 - 1


def invoke(exe, rows):
    return sp.check_output([exe], text=True, input="".join(" ".join(map(str, row)) + "\n" for row in rows)).splitlines()


def model(case, denied):
    cap, n, front, mode, left, right = case
    backing = int(cap > 0)
    calls = backing + n
    complete = denied < 0 or denied >= calls
    filled = n if complete else max(0, denied - backing)
    capacity = 1 << (cap - 1).bit_length() if cap else 0
    mask = capacity - 1
    first = min(filled, front)
    head = -first & mask
    q = list(range(first - 1, -1, -1)) + list(range(first, filled))
    takes = []
    hit = False
    if complete and left < n:
        if mode == 0 and right < n:
            q[left], q[right] = q[right], q[left]
            hit = True
        elif mode:
            edge = 0 if mode == 1 else len(q) - 1
            q[left], q[edge] = q[edge], q[left]
            takes.append((q.pop(edge), (head + edge) & mask))
            if mode == 1:
                head = (head + 1) & mask
            hit = True
    takes.extend((v, (head + i) & mask) for i, v in enumerate(q))
    h = 7 * 33 + hit
    for tag, _ in takes:
        h = ((33 * h + tag) * 33 + tag) & MASK
    return int(complete), h if complete else 0, calls if complete else denied + 1, takes


def reference(entry, args, denied):
    policy = ["--deny-allocation", str(denied)] if denied >= 0 else []
    return json.loads(sp.check_output([BIN / "nativeC", "reference", SOURCE, entry, *map(str, args), *policy,
                                       "--fuel", "3000000"]))


def compile_native(tmp, source_entry, symbol, driver, sanitize):
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SOURCE, source_entry, symbol]))
    exe = tmp / driver
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC", "cc"), "-std=c11", "-O2", *flags, "-I", CORE / "runtime", "-I", tmp,
            HERE / (driver + ".c"), "-o", exe], check=True)
    return exe


def check(tmp, sanitize):
    stock = tmp / "stock"
    sp.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", stock], check=True)
    exe = compile_native(tmp, "deque_swap_trace", "vive_swap_trace", "audit", sanitize)
    cases = set()
    for n in (0, 1, 2, 5, 8, 13):
        indices = {0, 1, n // 2, max(0, n - 1), n, MASK}
        for cap, front in product({n, n + 3}, {0, 1, n // 2, n}):
            cases.update((cap, n, front, mode, i, 0) for mode, i in product((1, 2), indices))
    cases = sorted(cases)
    stock_rows = invoke(stock, cases)
    trials = []
    for case, row in zip(cases, stock_rows, strict=True):
        assert int(row) == model(case, -1)[1], (case, row)
        trials.append((*case, -1))
        # Every original allocation ordinal, for each layout and operation.
        if case[4] == case[1] // 2 and case[5] in (0, case[1] // 2):
            trials.extend((*case, d) for d in range(case[1] + 2))
    outputs = iter(invoke(exe, trials))
    refs = residents = refusals = 0
    for i, trial in enumerate(trials):
        case, denied = trial[:-1], trial[-1]
        ok, h, attempts, takes = model(case, denied)
        frame = next(outputs).split()
        physical = [tuple(map(int, t.split(","))) for t in next(outputs).split()]
        cap, n, front, mode, left, _ = case
        expected_physical = takes
        if ok and left < n:
            f = min(n, front)
            initial = list(range(f - 1, -1, -1)) + list(range(f, n))
            mask = (1 << (cap - 1).bit_length()) - 1
            edge = 0 if mode == 1 else n - 1
            if left != edge:
                target, endpoint = ((pos - f) & mask for pos in (left, edge))
                expected_physical = [(initial[left], target), (initial[edge], endpoint), *takes[1:]]
        assert list(map(int, frame[:3])) == [ok, h, attempts] and physical == expected_physical, (trial, frame, physical, expected_physical)
        releases = [tuple(map(int, t.split(","))) for t in frame[3:]]
        assert releases == [(int(case[0] > 0) + tag, 16, tag) for tag, _ in takes], (trial, releases)
        residents += len(takes)
        refusals += not ok
        if i % 79 == 0:
            ref = reference("deque_swap_trace", case, denied)
            assert ref == dict(status="ok" if ok else "err", result=h if ok else None), (trial, ref)
            refs += 1
    assert next(outputs, None) is None
    print(len(cases), "Rust removal traces;", len(trials), "native histories;", refs, "deque Reference;",
          residents, "original payload and physical take matches;", refusals, "injected allocation refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), parser.parse_args().sanitize)
