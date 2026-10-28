"""Compare borrowed ring runs with Rust as_slices, including their actual resident addresses."""
import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile
from check import BIN, CORE, HERE, MAX, SOURCE, fill_model, invoke


def cases():
    for n in (0, 1, 2, 3, 4, 7, 8, 9, 13, 16, 17, 31):
        for pivot in range(n + 2):
            for side in range(2):
                first = pivot or n
                size = n - first if side else first
                for i in sorted({0, 1, *range(max(0, size - 1), size + 2), n, n + 1, MAX}):
                    yield n, pivot, i, side


def model(case, deny):
    n, pivot, index, side = case
    ok, attempts, q = fill_model(n, pivot, deny)
    if not ok:
        return ok, 0, attempts, q, (0, 0, 0)
    a = pivot or n
    b = n - a
    present = index < (b if side else a)
    value = (a if side else 0) + index + 1 if present else 0
    capacity = 1 << (n - 1).bit_length() if n else 0
    start = capacity - pivot if pivot else 0
    physical = (0 if side else start) + index if present else 0
    return ok, (a*257 + b)*257 + value, attempts, q, (int(present), value, physical)


def refused(tmp):
    prefix = f'import {os.path.relpath(CORE / "std/owned_deque.vive", tmp)}\n'
    sources = {
        "different parent": ("proc bad in a:ref<Deque<word>> b:ref<Deque<word>> ok = err =\n"
                             "  locals x:DequeRun<word>@a y:DequeRun<word>@a i:word item:ref<word>\n"
                             "  call deque_runs<word> a x y else fail\n  set i 0\n"
                             "  call deque_run_get<word> b x i item else fail\n  fault", "different view"),
        "live empty run": ("proc bad in q:Deque<word> ok = err =\n"
                           "  locals v:ref<Deque<word>> x:DequeRun<word>@v y:DequeRun<word>@v\n"
                           "  ref.local v q\n  call deque_runs<word> v x y else fail\n"
                           "  drop x\n  drop v\n  drop y\n  fault", "live read span or reference"),
        "mutate parent": ("proc bad in q:Deque<word> ok = err =\n"
                          "  locals v:ref<Deque<word>> x:DequeRun<word>@v y:DequeRun<word>@v item:word\n"
                          "  ref.local v q\n  call deque_runs<word> v x y else fail\n"
                          "  call deque_pop_front<word> q item else fail\n  fault", "live read span or reference"),
        "forge run": ("proc bad in v:ref<Deque<word>> x?:DequeRun<word>@v ok = x err =\n"
                      "  locals start:word len:word\n  set start 0\n  set len 99\n"
                      "  pack x start len\n  return ok", "private"),
    }
    for label, (source, message) in sources.items():
        path = tmp / "bad.vive"
        path.write_text(prefix + source + "\nfail:\n  fault\nend\n")
        r = sp.run([BIN / "vive", "check", path], capture_output=True, text=True)
        assert r.returncode == 1 and message in r.stderr, (label, r.stderr)
    return len(sources)


def check_runs(tmp, sanitize):
    negatives = refused(tmp)
    stock, native = tmp / "stock", tmp / "native"
    sp.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", stock], check=True)
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SOURCE, "run_trace", "vive_search"]))
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", tmp, "-I", CORE / "runtime",
            HERE / "audit.c", "-o", native], check=True)
    cube = list(cases())
    trials = []
    for case, row in zip(cube, invoke(stock, cube, "--runs"), strict=True):
        ok, h, attempts, _, _ = model(case, -1)
        assert list(map(int, row.split())) == [int(ok), h], (case, row, h)
        n, pivot, i, _ = case
        sweep = n in (0, 7, 17) and pivot in (0, 1, n//2, n) and i in (0, n, MAX)
        trials.extend([(*case, d) for d in range(-1, attempts + 1)] if sweep else [(*case, -1)])
    refs = residents = 0
    for j, (case, row, observed) in enumerate(zip(trials, invoke(native, trials), invoke(native, trials, "--reads"), strict=True)):
        ok, h, attempts, q, read = model(case[:-1], case[-1])
        status, digest, calls, *events = row.split()
        assert (int(status), int(digest), int(calls)) == (ok, h, attempts), (case, row)
        assert [tuple(map(int, event.split(","))) for event in events] == q, (case, row)
        assert tuple(map(int, observed.split())) == read, (case, observed, read)
        residents += read[0]
        if j % 67 == 0:
            policy = ["--deny-allocation", str(case[-1])] if case[-1] >= 0 else []
            result = sp.check_output([BIN / "nativeC", "reference", SOURCE, "run_trace", *map(str, case[:-1]),
                                      *policy, "--fuel", "1800000"])
            assert json.loads(result) == dict(status="ok" if ok else "err", result=h if ok else None)
            refs += 1
    print(f"{len(cube)} Rust as_slices cases; {len(trials)} native allocation histories; {refs} Reference; "
          f"{residents} exact borrowed positions with original payload pointers; {negatives} checker refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as d:
        check_runs(Path(d), p.parse_args().sanitize)
