"""Compare checked deque ranges with Rust and observe the original borrowed cells."""
import argparse
from collections import deque
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "probe.vive"
MASK = (1 << 64) - 1


def lines(exe, cases):
    data = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    return sp.check_output([exe], input=data, text=True).splitlines()


def fold(h, x):
    return (h * 33 + x) & MASK


def expected(case, denied):
    cap, n, front, start, stop, mode = case
    backing = int(cap != 0)
    calls = backing + n
    ok = denied < 0 or denied >= calls
    filled = n if ok else max(0, denied - backing)
    mask = (1 << (cap - 1).bit_length()) - 1 if cap else 0
    f = min(filled, front)
    ring = list(range(f - 1, -1, -1)) + list(range(f, filled))
    physical = {tag: (i - f) & mask for i, tag in enumerate(ring)}
    # The implicit slots disposer visits occupied positions from high to low.
    releases = [(backing + tag, 16, tag) for tag in sorted(ring, key=physical.get, reverse=True)]
    if not ok:
        return False, 0, denied + 1, releases, []
    valid = start <= stop <= n
    h = fold(7, int(valid))
    reads = []
    if valid:
        interval = deque(ring[start:stop])
        back = mode & 1
        while True:
            h = fold(h, len(interval))
            if not interval:
                break
            tag = interval.pop() if back else interval.popleft()
            reads.append((tag, physical[tag]))
            h = fold(fold(h, tag), tag ^ 90)
            if mode >= 2:
                back ^= 1
    return True, h, calls, releases, reads


def negative(tmp):
    lib = os.path.relpath(CORE / "std/owned_deque.vive", tmp)
    local = ("proc bad in q:Deque<word> start:word stop:word ok = err =\n"
             "  locals root:ref<Deque<word>> it:DequeIter<word>@root item:ref<word> moved:word\n"
             "  ref.local root q\n  call deque_range<word> root start stop it else no_range\n")
    other = ("proc bad in a:ref<Deque<word>> b:ref<Deque<word>> start:word stop:word ok = err =\n"
             "  locals it:DequeIter<word>@a item:ref<word>\n"
             "  call deque_range<word> a start stop it else no_range\n")
    for source, message in (
        (other + "  call deque_iter_next<word> b it item else no_item", "different view"),
        (local + "  call deque_pop_front<word> q moved else no_item", "live read span or reference"),
        (local + "  call deque_iter_next_back<word> root it item else no_item\n"
                 "  drop it\n  drop root", "live read span or reference"),
    ):
        path = tmp / "bad.vive"
        path.write_text(f"import {lib}\n{source}\n  fault\nno_range:\n  fault\nno_item:\n  fault\nend\n")
        result = sp.run([BIN / "vive", "check", path], capture_output=True, text=True)
        assert result.returncode == 1 and message in result.stderr, result.stderr


def check(tmp, sanitize):
    negative(tmp)
    stock = tmp / "stock"
    sp.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", stock], check=True)
    exported = sp.check_output([BIN / "nativeC", "export", SOURCE, "range_trace", "vive_range"], text=True)
    resolver = HERE.parent / "slice-match/query-only/Worker.lean"
    symbol = sp.check_output(["lean", "--run", resolver, SOURCE, "range_trace", "read_range_item"], text=True).strip()
    signature = rf"(static inline bool {symbol}\(const vv_ref_[0-9]+ \*restrict a0,[^\n]*\) \{{)"
    observed, insertions = re.subn(signature, r"\1\n  observe_returned(*a0);", exported)
    assert insertions == 1, symbol
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    for name, code in [("normal", exported), ("observed", observed)]:
        (tmp / "unit.c").write_text(code)
        sp.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime", "-I", tmp,
                HERE / "audit.c", "-o", tmp / name], check=True)
    cases = set()
    for n in (0, 1, 2, 5, 8, 13):
        bounds = {0, 1, n // 2, max(0, n - 1), n, n + 1, MASK}
        cases.update((cap, n, front, low, high, mode) for cap, front, low, high, mode in
                     product({n, n + 3}, {0, 1, n // 2, n}, bounds, bounds, range(4)))
    cases = sorted(cases)
    trials = [(case, -1) for case in cases]
    for case, line in zip(cases, lines(stock, cases), strict=True):
        _, h, _, _, reads = expected(case, -1)
        assert line == f"{h}|" + " ".join(str(tag) for tag, _ in reads), (case, line, h, reads)
        _, n, _, low, high, mode = case
        if low == 0 and high == n and mode == 2:
            trials.extend((case, d) for d in range(n + 2))
    args = [(*c, d) for c, d in trials]
    normal, observed = lines(tmp / "normal", args), lines(tmp / "observed", args)
    assert len(normal) == len(observed) == 2 * len(trials)
    nr, reads_checked, refused = 0, 0, 0
    for i, (case, denied) in enumerate(trials):
        ok, h, allocs, releases, reads = expected(case, denied)
        header = " ".join([str(int(ok)), str(h), str(allocs), *(f"{a},{size},{tag}" for a, size, tag in releases)])
        assert normal[2*i:2*i+2] == [header, ""], (case, denied, normal[2*i:2*i+2], header)
        positions = " ".join(f"{tag},{pos}" for tag, pos in reads)
        assert observed[2*i:2*i+2] == [header, positions], (case, denied, observed[2*i:2*i+2], positions)
        reads_checked += len(reads)
        refused += not ok
        if i % 127 == 0 or (denied >= 0 and case[0] == case[1] and case[2] == case[1] // 2):
            policy = ["--deny-allocation", str(denied)] if denied >= 0 else []
            answer = json.loads(sp.check_output([BIN / "nativeC", "reference", SOURCE, "range_trace", *map(str, case),
                                                *policy, "--fuel", "3000000"]))
            assert answer == dict(status="ok" if ok else "err", result=h if ok else None), (case, denied, answer)
            nr += 1
    print(len(cases), "Rust ranges;", len(trials), "pristine and observed native histories;", nr, "Reference;",
          reads_checked, "original slot and payload matches;", refused, "allocation refusals; 3 invalid loans rejected")


def held(tmp, sanitize):
    source = HERE / "held.vive"
    object_c = sp.check_output([BIN / "nativeC", "export", source, "held_range", "vive_shift"])
    (tmp / "unit.c").write_bytes(object_c)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    exe = tmp / "held"
    sp.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime", "-I", tmp,
            HERE.parent / "vector-shifts/audit.c", "-o", exe], check=True)
    trials = list(product((0, 9, MASK), (0, 7, MASK), range(5), range(2), (-1, 0, 1, 2, 3)))
    nref = 0
    for i, (case, line) in enumerate(zip(trials, lines(exe, trials), strict=True)):
        a, b, plan, reverse, denied = case
        ok = denied < 0 or denied >= 3
        id = (b if reverse else a) if plan == 0 else [b, 17, 19, 19][plan-1]
        h = fold(7, id) if ok else 0
        events = [(2, b), (1, a)] if ok else [(1, a)] if denied == 2 else []
        calls = 3 if ok else denied + 1
        expected_line = " ".join([str(int(ok)), str(h), str(calls), *(f"{idx},16,{v}" for idx, v in events)])
        assert line == expected_line, (case, line, expected_line)
        if i % 17 == 0:
            policy = ["--deny-allocation", str(denied)] if denied >= 0 else []
            answer = json.loads(sp.check_output([BIN / "nativeC", "reference", source, "held_range", *map(str, case[:4]),
                                                *policy, "--fuel", "3000000"]))
            assert answer == dict(status="ok" if ok else "err", result=h if ok else None), (case, answer)
            nref += 1
    print(len(trials), "mandatory-owner reuse and explicit release histories;", nref, "Reference")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as directory:
        options = parser.parse_args()
        check(Path(directory), options.sanitize)
        held(Path(directory), options.sanitize)
