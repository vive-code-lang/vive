"""Check stable logical order and every physical take while filling a moving hole."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
MASK = 2**64 - 1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls, native_rows, owner_trace, trace_events


def shift_rows(exe, trials):
    # Each trial produces one owner trace followed by one row of physical moves.
    rows = iter(native_rows(exe, ((*case, deny) for case, deny in trials)))
    return zip(trials, rows, rows, strict=True)


def fold(h, word):
    return (33*h + word) & MASK


def long_shifts(insert):
    # Place the seam at the first, middle or last move, or just beyond
    # the path. Cover both directions around the scalar/run crossover.
    n = 61
    for d in (23, 24, 25):
        for span in (0, d//2, d-1, d):
            front = span if insert else d-span
            yield 64, n, front, 1, d, 0
            front = n-span if insert else n-d+span
            yield 64, n, front, 1, n-d if insert else n-d-1, 0


def expected(case, denied):
    cap, n, front, count, first, second = case
    backing = int(cap > 0)
    ok = denied < 0 or denied >= backing + n
    filled = n if ok else max(0, denied - backing)
    f = min(filled, front)
    q = list(range(f-1, -1, -1)) + list(range(f, filled))
    capacity = 1 << (cap - 1).bit_length() if cap else 0
    mask = capacity - 1
    head = -f & mask
    h, takes, released = 7, [], []

    def consume(item):
        nonlocal h
        released.append((backing + item, 16, item & 1))
        h = fold(fold(h, item & 1), item & 1)

    if ok:
        for index in (first, second)[:count]:
            h = fold(h, int(index < len(q)))
            if index >= len(q):
                continue
            takes.append((q[index], (head+index) & mask))
            right = len(q)-index-1
            shift_front = index <= right
            path = range(index-1, -1, -1) if shift_front else range(index+1, len(q))
            takes.extend((q[k], (head+k) & mask) for k in path)
            if shift_front:
                head = (head+1) & mask
            consume(q.pop(index))
    for i, item in enumerate(q):
        takes.append((item, (head+i) & mask))
        consume(item)
    return (int(ok), h if ok else 0, n + backing if ok else denied+1), released, takes


def reject_borrowed_removal(tmp):
    path = tmp / "borrowed.vive"
    path.write_text("""import std.deque_storage (Deque, deque_remove)
fn bad edit q:Deque<word>, index:word
  using loan := &q
  item := deque_remove(edit q, index)?
""")
    result = sp.run([BIN / "vive", "check", path], capture_output=True, text=True)
    assert result.returncode == 1 and "live read span or reference" in result.stderr, result.stderr


def check(tmp, sanitize):
    reject_borrowed_removal(tmp)
    source = HERE / "trace.vive"
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", source, "shift_trace", "vive_swap_trace"]))
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    native, stock = tmp / "shift", tmp / "stock"
    sp.run([os.getenv("CC","cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime", "-I", tmp,
            HERE.parent / "deque-swap/audit.c", "-o", native], check=True)
    sp.run([os.getenv("RUSTC","rustc"), "--edition=2021","-O",HERE/"stock.rs","-o",stock],check=True)
    cases = set(long_shifts(insert=False))
    for n in (0, 1, 2, 3, 5, 8, 13):
        indices = {0, 1, n//2, max(0,n-1), n, MASK}
        for cap, front in product({n,n+3}, {0,1,n//2,n}):
            cases.update((cap,n,front,1,i,0) for i in indices)
            cases.update((cap,n,front,2,i,j) for i,j in product(indices,indices))
    cases = sorted(cases)
    trials = [(case,-1) for case in cases]
    for case, value in zip(cases,native_rows(stock, cases),strict=True):
        assert expected(case,-1)[0][1]==int(value), (case,value)
        if case[3]==2 and case[4]==case[5]==case[1]//2:
            trials.extend((case,d) for d in range(case[1]+2))
    refs = []
    positions = denials = 0
    for (case, deny), row, moves in shift_rows(native, trials):
        result, release, takes = expected(case, deny)
        assert owner_trace(row) == (*result, release), (case, deny, row, result, release)
        assert trace_events(moves.split()) == takes, (case, deny, moves, takes)
        positions += len(takes)
        denials += not result[0]
        refs.append(Call('shift_trace', case, result[1] if result[0] else None, fuel=3_500_000, deny=deny))
    check_calls(source, refs, CORE)
    print(len(cases),'Rust histories;',len(trials),'native;',len(refs),'Reference;',positions,'original position and payload observations;',denials,'allocation refusals')


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as d:check(Path(d),ap.parse_args().sanitize)
