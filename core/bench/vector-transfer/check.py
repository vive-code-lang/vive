"""Exercise successful Rust transfers and refused Vive storage moves with original owner tags."""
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
SOURCE = HERE / "transfer.vive"
MASK = 2**64 - 1


def model(case, deny, duty=False):
    n, m, mode, arg = case
    events = []
    attempts = 0
    h = 7

    def allocate(count):
        nonlocal attempts
        if count == 0:
            return True
        attempts += 1
        return attempts - 1 != deny

    def fold(x):
        nonlocal h
        h = (h * 33 + x) & MASK

    def fill(vec, tags):
        for tag in tags:
            if not allocate(2):
                return False
            vec.append((attempts - 1, 16, tag))
        return True

    def settle(vec, observe=False, length=False):
        if length:
            fold(len(vec))
        for item in reversed(vec):
            events.append(item)
            if observe:
                fold(item[2])

    vec, donor = [], []
    if duty:
        if not allocate(2) or not allocate(1) or not fill(vec, [n]) or not fill(donor, [m]):
            settle(donor)
            settle(vec)
            return False, 0, attempts, events
        vec += donor
        if mode > 2 or not allocate(2 - mode):
            settle(vec)
            return False, 0, attempts, events
        settle(vec[mode:], True)
        settle(vec[:mode], True)
        return True, h, attempts, events

    cap = n + (arg if mode == 0 else 0)
    if not allocate(cap) or not fill(vec, range(n)) or not allocate(m) or not fill(donor, range(100, 100+m)):
        settle(donor)
        settle(vec)
        return False, 0, attempts, events

    needed = n + (m if mode == 0 else 0 if mode == 1 else arg)
    if mode == 1:
        ok = arg <= n and allocate(n - arg)
        fold(int(ok))
        if ok:
            settle(vec[arg:], True, True)
            vec = vec[:arg]
    else:
        target = needed
        if mode != 3 and target > cap:
            target = max(2 * cap if cap else 4, needed)
        ok = target <= cap or (target <= MASK // 16 and allocate(target))
        if ok:
            cap = max(cap, target)
            if mode == 0:
                vec += donor
                donor = []
        fold(int(ok))
    fold(int(cap >= needed & MASK))
    settle(donor, True, True)
    settle(vec, True, True)
    return True, h, attempts, events


def lines(exe, cases, *args):
    data = "".join(" ".join(map(str, row)) + "\n" for row in cases)
    return sp.check_output([exe, *args], input=data, text=True).splitlines()


def reference(entry, case, deny, ok, value):
    refusal = ["--deny-allocation", str(deny)] if deny >= 0 else []
    output = sp.check_output([BIN / "nativeC", "reference", SOURCE, entry, *map(str, case),
                              *refusal, "--fuel", "1500000"])
    assert json.loads(output) == {"status": "ok" if ok else "err", "result": value if ok else None}, (entry, case, deny)


def cases():
    for n, m in product((0, 1, 3, 8, 17), (0, 1, 4, 9)):
        for mode in range(4):
            args = ({0, 1, m, m+1} if mode == 0 else {0, 1, n // 2, n, n+1, MASK} if mode == 1
                    else {0, 1, 3, n+1, 19, MASK-n, MASK})
            for arg in sorted(args):
                yield (n, m, mode, arg)


def negatives(tmp):
    path = os.path.relpath(CORE / "std/vector_transfer.vive", tmp)
    clients = {
        "alias": ("proc bad in a:Vector<word> ok = err =\n  call vector_append<word> a a -> done done\ndone:\n  return ok", "duplicate slot in call"),
        "live-loan": ("proc bad in v:Vector<word> x:word s?:Vector<word> ok = s err =\n"
                      "  locals loan:ref<Vector<word>>\n  ref.local loan v\n"
                      "  call vector_split_off<word> v x s -> yes no\nyes:\n  drop loan\n  return ok\n"
                      "no:\n  drop loan\n  return err", "live read span or reference"),
        "discard": ("proc bad in v:Vector<Duty> ok - err -\n  drop v\n  return ok", "no implicit disposer"),
    }
    for label, (body, expected) in clients.items():
        p = tmp / (label + ".vive")
        p.write_text(f"import {path}\nresource Duty box:owner\n{body}\nend\n")
        result = sp.run([BIN / "vive", "check", p], text=True, capture_output=True)
        assert result.returncode == 1 and expected in result.stderr, (label, result.stderr)


def check(tmp, sanitize):
    rust = tmp / "stock"
    sp.run([os.getenv("RUSTC","rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", rust], check=True)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    for entry, duty, rows in [
        ("transfer_trace", False, list(cases())),
        ("held_transfer", True, [(*t, 0) for t in product((0, 1, MASK), (0, 1, MASK), (0, 1, 2, 3, MASK))]),
    ]:
        (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SOURCE, entry, "vive_shift"]))
        exe = tmp / entry
        sp.run([os.getenv("CC","cc"), "-O2", "-std=c11", *flags, "-I", tmp, "-I", CORE / "runtime",
                HERE.parent / "vector-shifts/audit.c", "-o", exe], check=True)
        for case, row in zip(rows, lines(rust, rows, *(["held"] if duty else [])), strict=True):
            ok, h, _, events = model(case, -1, duty)
            assert list(map(int, row.split())) == [int(ok), h, *(tag for _, _, tag in events)], (case, row)
        trials = [(*case, deny) for case in rows for deny in [-1, *range(model(case,-1,duty)[2]+1)]]
        refs = 0
        for i, (trial, row) in enumerate(zip(trials, lines(exe, trials), strict=True)):
            case, deny = trial[:4], trial[4]
            ok, h, calls, events = model(case, deny, duty)
            fields = row.split()
            assert list(map(int, fields[:3])) == [int(ok), h, calls], (entry, trial, row, calls)
            assert [tuple(map(int,x.split(","))) for x in fields[3:]] == events, (entry, trial, row, events)
            if i % (13 if duty else 59) == 0 or (deny == -1 and (duty or case[0] <= 1)):
                reference(entry, case, deny, ok, h)
                refs += 1
        print(entry, len(rows), "stock,", len(trials), "allocation histories,", refs, "Reference", flush=True)
    negatives(tmp)
    print("3 checker refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), parser.parse_args().sanitize)
