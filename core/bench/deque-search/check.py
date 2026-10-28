"""Check sorted logical ring searches, physical wraps and explicit owner settlement."""
import argparse
from bisect import bisect_left, bisect_right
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
MAX = 2**64 - 1


def cases():
    for n in (0, 1, 2, 3, 4, 7, 8, 9, 13, 16, 17, 31):
        for pivot, resident in product(range(n + 2), range(2)):
            queries = {*range(n + 2), MAX} if resident else {*range(2 * (n // 4) + 4), MAX}
            for query in sorted(queries):
                yield n, pivot, query, resident


def fill_model(n, pivot, denied):
    if pivot > n:
        return False, 0, []
    attempts = int(n != 0)
    if n and denied == 0:
        return False, 1, []
    q = []
    for i in [*reversed(range(pivot)), *range(pivot, n)]:
        if denied == attempts:
            return False, attempts + 1, q
        item = (attempts, 16, i)
        attempts += 1
        q.insert(0 if i < pivot else len(q), item)
    return True, attempts, q


def model(case, denied):
    n, pivot, query, resident = case
    ok, attempts, q = fill_model(n, pivot, denied)
    if not ok:
        return False, 0, attempts, q
    rank = lambda i: 2 * (i // 4)
    events = []
    if resident:
        if query >= n:
            return False, 0, attempts, q
        needle = rank(query)
    else:
        if denied == attempts:
            return False, 0, attempts + 1, q
        events.append((attempts, 16, 1000))
        attempts += 1
        needle = query
    ranks = [rank(i) for i in range(n)]
    lo, hi = bisect_left(ranks, needle), bisect_right(ranks, needle)
    found = lo < hi
    h = (((lo * 257 + hi) * 257 + lo) * 2 + found) * 257 + (lo if found else 0)
    return True, h, attempts, events + q


def invoke(exe, rows, *args):
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    return sp.check_output([exe, *args], input=data, text=True).splitlines()


def check(tmp, sanitize):
    exe, stock = tmp / "native", tmp / "stock"
    sp.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", stock], check=True)
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SOURCE, "search_trace", "vive_search"]))
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", tmp, "-I", CORE / "runtime",
            HERE / "audit.c", "-o", exe], check=True)

    cube = list(cases())
    trials = []
    for row, case in zip(invoke(stock, cube), cube, strict=True):
        ok, h, attempts, _ = model(case, -1)
        assert list(map(int, row.split())) == [int(ok), h], (case, row)
        n, pivot, query, resident = case
        sweep = n in (0, 7, 17) and pivot in (0, 1, n // 2, n) and query in (0, 3, n, MAX)
        trials.extend([(*case, d) for d in range(-1, attempts + 1)] if sweep else [(*case, -1)])
    ref_count = 0
    for i, (case, row) in enumerate(zip(trials, invoke(exe, trials), strict=True)):
        ok, h, attempts, events = model(case[:-1], case[-1])
        observed, digest, calls, *tokens = row.split()
        assert (int(observed), int(digest), int(calls)) == (ok, h, attempts), (case, row, h, attempts)
        assert [tuple(map(int, token.split(","))) for token in tokens] == events, (case, row, events)
        if i % 61 == 0 or (case[0] == 7 and case[1:3] == (3, 3) and case[-1] == -1):
            policy = ["--deny-allocation", str(case[-1])] if case[-1] >= 0 else []
            out = sp.check_output([BIN / "nativeC", "reference", SOURCE, "search_trace", *map(str, case[:-1]),
                                   *policy, "--fuel", "1800000"])
            assert json.loads(out) == dict(status="ok" if ok else "err", result=h if ok else None), (case, out)
            ref_count += 1
    summary, = invoke(exe, trials, "--summary")
    inserted, taken, equal_wraps = map(int, summary.split())
    assert inserted == taken and equal_wraps
    print(f"{len(cube)} Rust cases; {len(trials)} native histories; {ref_count} Reference; "
          f"{taken} original resident pointers and {equal_wraps} adjacent equal ranks across a physical wrap")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder), parser.parse_args().sanitize)
