"""Compare bounded double-ended drains and original owner custody with Rust Vec."""
import argparse
from functools import cache
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SRC = HERE / "range.vive"
MASK = 2**64 - 1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import check_owner_calls, native_rows


@cache
def normal(n, first, end, mode):
    items = list(range(n))
    events = []
    h = 7
    def mix(value):
        nonlocal h
        h = (h * 33 + value) & MASK
    if first > end or end > n:
        mix(2)
    else:
        mix(1)
        selected = items[first:end]
        del items[first:end]
        step = 0
        while True:
            mix(len(selected))
            if not selected or mode == 4 or (mode == 5 and step == 1):
                events.extend(selected)
                break
            back = mode == 5 or ((mode ^ (step if mode >= 2 else 0)) & 1)
            item = selected.pop(-1 if back else 0)
            events.append(item)
            mix(item)
            step += 1
    mix(len(items))
    mix(n + 2)
    for item in [n, *reversed(items)]:
        mix(item)
        events.append(item)
    return h, events


def expected(case, deny):
    n = case[0]
    if deny == 0:
        return False, 0, 1, []
    if 1 <= deny <= n:
        return False, 0, deny + 1, list(range(deny - 2, -1, -1))
    h, events = normal(*case)
    if deny == n + 1:
        return False, 0, n + 2, [item for item in events if item != n]
    return True, h, n + 2, events


def build(tmp, name, cc, flags):
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SRC, name, "vive_shift"]))
    executable = tmp / name
    sp.run([cc, "-O2", "-std=c11", *flags, "-I", tmp, "-I", CORE / "runtime",
            HERE.parent / "vector-shifts/audit.c", "-o", executable], check=True)
    return executable


def drain_trace(case, deny):
    ok, h, attempts, tags = expected(case, deny)
    return ok, h, attempts, [(item + 1, 16, item) for item in tags]


def held_trace(case, deny):
    a, b, _, _ = case
    if 0 <= deny < 3:
        return False, 0, deny + 1, [(1, 16, a)] if deny == 2 else []
    h = ((7 * 33 + b) * 33 + a) & MASK
    return True, h, 3, [(2, 16, b), (1, 16, a)]


def held_resource(tmp, rust, cc, flags):
    exe = build(tmp, "held_trace", cc, flags)
    cases = [(a, b, transfer, 0) for a, b, transfer in product((0, 1, MASK), (0, 1, MASK), (0, 1))]
    for case, stock in zip(cases, native_rows(rust, cases, "held"), strict=True):
        _, h, _, events = held_trace(case, -1)
        assert list(map(int, stock.split())) == [h, *(tag for _, _, tag in events)], (case, stock)
    trials = [(*case, deny) for case in cases for deny in (-1, 0, 1, 2, 3)]
    refs = check_owner_calls(CORE, SRC, "held_trace", exe, trials, held_trace, fuel=1_500_000)
    return len(cases), len(trials), refs


def negative(tmp):
    module = os.path.relpath(CORE / "std/vector_into_iter.vive", tmp)
    prefix = f"import {module}\nresource Duty box:owner\n"
    examples = [
        ("discard", "proc bad in d:VectorDrain<word> ok - err -\n  drop d\n  return ok",
         "no implicit disposer"),
        ("implicit-settlement", "proc bad in d:VectorDrain<Duty> v?:Vector<Duty> ok v err d\n"
         "  call vector_drain_close<Duty> d v -> done fail\ndone:\n  return ok\nfail:\n  return err",
         "no implicit disposer"),
        ("forge", "proc bad in item:VectorIntoIter<word> d?:VectorDrain<word> ok d err item\n"
         "  pack d item\n  return ok", "private"),
        ("live-vector-loan", "proc bad in v:Vector<word> a:word b:word d?:VectorDrain<word> ok a b d err v a b\n"
         "  locals view:ref<Vector<word>>\n  ref.local view v\n"
         "  call vector_drain<word> v a b d -> done fail\ndone:\n  drop view\n  return ok\n"
         "fail:\n  drop view\n  return err", "live read span or reference"),
    ]
    for name, body, diagnostic in examples:
        source = tmp / (name + ".vive")
        source.write_text(prefix + body + "\nend\n")
        result = sp.run([BIN / "vive", "check", source], text=True, capture_output=True)
        assert result.returncode == 1 and diagnostic in result.stderr, (name, result.stderr)
    return len(examples)


def check(tmp, sanitize):
    cc = os.getenv("CC", "cc")
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    rust = tmp / "stock"
    sp.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", rust], check=True)
    exe = build(tmp, "range_trace", cc, flags)
    cases = []
    for n in (0, 1, 2, 5, 9, 17):
        boundaries = sorted({0, 1, n // 2, max(n - 1, 0), n, n + 1, MASK})
        cases.extend((n, a, b, mode) for a, b, mode in product(boundaries, boundaries, range(6)))
    stocks = native_rows(rust, cases)
    for case, stock in zip(cases, stocks, strict=True):
        h, tags = normal(*case)
        assert list(map(int, stock.split())) == [h, *tags], (case, stock, h, tags)
    trials = [(*case, d) for case in cases for d in (-1, *range(case[0] + 3))]
    refs = check_owner_calls(CORE, SRC, "range_trace", exe, trials, drain_trace, fuel=1_500_000)
    held, held_trials, held_refs = held_resource(tmp, rust, cc, flags)
    rejects = negative(tmp)
    print(f"{len(cases)} stock bounded drains, {len(trials)} allocation/drop histories, {refs} Reference; "
          f"{held} held-owner Rust histories, {held_trials} held-owner allocation histories, "
          f"{held_refs} held-owner Reference, {rejects} checker refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), parser.parse_args().sanitize)
