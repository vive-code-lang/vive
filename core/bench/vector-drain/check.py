"""Compare bounded double-ended drains and original owner custody with Rust Vec."""
import argparse
from functools import cache
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SRC = HERE / "range.vive"
MASK = 2**64 - 1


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


def lines(exe, cases, *args):
    data = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    return sp.check_output([exe, *args], text=True, input=data).splitlines()


def build(tmp, name, cc, flags):
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SRC, name, "vive_shift"]))
    executable = tmp / name
    sp.run([cc, "-O2", "-std=c11", *flags, "-I", tmp, "-I", CORE / "runtime",
            HERE.parent / "vector-shifts/audit.c", "-o", executable], check=True)
    return executable


def reference(entry, case, deny, ok, h):
    policy = ["--deny-allocation", str(deny)] if deny >= 0 else []
    result = json.loads(sp.check_output([BIN / "nativeC", "reference", SRC, entry,
                                         *map(str, case), *policy, "--fuel", "1500000"]))
    assert result == {"status": "ok" if ok else "err", "result": h if ok else None}, (case, deny, result)


def held_resource(tmp, rust, cc, flags):
    exe = build(tmp, "held_trace", cc, flags)
    cases = [(a, b, transfer, 0) for a, b, transfer in product((0, 1, MASK), (0, 1, MASK), (0, 1))]
    stocks = lines(rust, cases, "held")
    trials = refs = 0
    for case, stock in zip(cases, stocks, strict=True):
        a, b, _, _ = case
        h = ((7 * 33 + b) * 33 + a) & MASK
        assert list(map(int, stock.split())) == [h, b, a], (case, stock)
        denies = (-1, 0, 1, 2, 3)
        results = lines(exe, [(*case, d) for d in denies])
        for deny, result in zip(denies, results, strict=True):
            ok = deny in (-1, 3)
            calls = 3 if ok else deny + 1
            events = [(2, 16, b), (1, 16, a)] if ok else [(1, 16, a)] if deny == 2 else []
            fields = result.split()
            assert list(map(int, fields[:3])) == [int(ok), h if ok else 0, calls], (case, deny, fields)
            assert [tuple(map(int, x.split(","))) for x in fields[3:]] == events, (case, deny, fields)
            if deny in (-1, 2):
                reference("held_trace", case, deny, ok, h)
                refs += 1
            trials += 1
    return len(cases), trials, refs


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
    stocks = lines(rust, cases)
    for case, stock in zip(cases, stocks, strict=True):
        h, tags = normal(*case)
        assert list(map(int, stock.split())) == [h, *tags], (case, stock, h, tags)
    trials = [(*case, d) for case in cases for d in (-1, *range(case[0] + 3))]
    outputs = lines(exe, trials)
    refs = 0
    for i, (trial, output) in enumerate(zip(trials, outputs, strict=True)):
        case, deny = trial[:4], trial[4]
        ok, h, calls, tags = expected(case, deny)
        fields = output.split()
        assert list(map(int, fields[:3])) == [int(ok), h, calls], (trial, fields)
        assert [tuple(map(int, x.split(","))) for x in fields[3:]] == [
            (item + 1, 16, item) for item in tags], (trial, fields, tags)
        if i % 83 == 0 or (deny == -1 and case[0] <= 2 and case[1] <= case[2] <= case[0]):
            reference("range_trace", case, deny, ok, h)
            refs += 1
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
