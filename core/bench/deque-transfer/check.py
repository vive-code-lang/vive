"""Compare VecDeque transfers against Rust and an independent allocation-failure model."""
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
MASK = (1 << 64) - 1


def cases():
    sizes = [(0, 0), (0, 5), (1, 0), (1, 4), (2, 7), (3, 8),
             (5, 1), (5, 7), (7, 2), (9, 13), (13, 2), (13, 13)]
    for n, m in sizes:
        ends = {(0, 0), (min(n, 1), min(m, 1)), (n // 2, m // 2),
                (max(0, n - 1), m), (n, m // 2)}
        for cap, (front_a, front_b) in product(sorted({n, n + 3, (n + 1) // 2}), sorted(ends)):
            base = (cap, n, m, front_a, front_b)
            yield (*base, 0, 0)
            if m:
                yield (*base, 3, 0)
            for at in sorted({0, 1, n // 2, n, n + 1, MASK}):
                yield (*base, 1, at)
            for extra in sorted({0, 1, m, n + 4, MASK}):
                yield (*base, 2, extra)
                yield (*base, 4, extra)


def capacity(request):
    return 1 << (request - 1).bit_length() if request else 0


def model(case, deny):
    cap, n, m, front_a, front_b, mode, arg = case
    attempts, h, events = 0, 7, []

    def allocate():
        nonlocal attempts
        attempts += 1
        return attempts - 1 != deny

    def fill(cap, length, front, base):
        cap = capacity(cap)
        q = []
        if cap and not allocate():
            return False, q, cap
        for i in range(length):
            token = (attempts, 16, base + i)
            if not allocate():
                return False, q, cap
            if len(q) == cap:
                if not allocate():
                    events.append(token)
                    return False, q, cap
                cap = 2 * cap if cap else 4
            q.insert(0 if i < front else len(q), token)
        return True, q, cap

    def mix(x):
        nonlocal h
        h = (h * 33 + x) & MASK

    def consume(q):
        mix(len(q))
        for token in q:
            mix(token[2])
            mix(token[2])
            mix(token[2] ^ 90)
            events.append(token)

    ok, a, cap = fill(cap, n, front_a, 0)
    b = []
    if ok:
        ok, b, _ = fill(m, m, front_b, 100)
    if not ok:
        # Setup failure still settles every constructed item in deque order.
        events.extend(b)
        events.extend(a)
        return False, 0, attempts, events

    if mode == 1:
        ok = arg <= n and (arg == n or allocate())
        mix(int(ok))
        if ok:
            consume(a[arg:])
            del a[arg:]
    else:
        append = mode in (0, 3)
        required = n + (m if append else arg)
        ok = required <= (1 << 63) and (required <= cap or allocate())
        mix(int(ok))
        if ok and append:
            a.extend(b)
            b.clear()
            if mode == 3:
                b.append(a.pop())
    consume(b)
    consume(a)
    return True, h, attempts, events


def invoke(program, cases, *args):
    data = "".join(" ".join(map(str, row)) + "\n" for row in cases)
    return sp.check_output([program, *args], input=data, text=True).splitlines()


def refusals(tmp):
    lib = os.path.relpath(CORE / "std/owned_deque.vive", tmp)
    examples = {
        "self-append": ("proc bad in q:Deque<word> ok = err =\n"
                        "  call deque_append<word> q q -> yes no\nyes:\n  return ok\nno:\n  return err", "duplicate slot in call"),
        "split-borrow": ("proc bad in q:Deque<word> tail?:Deque<word> ok = tail err =\n"
                         "  locals p:ref<Deque<word>> held:ref<word> at:word\n  set at 0\n  ref.local p q\n"
                         "  call deque_front<word> p held else miss\n"
                         "  call deque_split_off<word> q at tail -> yes no\n"
                         "yes:\n  drop held\n  drop p\n  return ok\n"
                         "no:\n  drop held\nmiss:\n  drop p\n  return err", "'q' has a live read span or reference"),
    }
    for name,(body,reason) in examples.items():
        path = tmp / (name + ".vive")
        path.write_text(f"import {lib}\n{body}\nend\n")
        result = sp.run([BIN / "vive", "check", path],capture_output=True,text=True)
        assert result.returncode == 1 and reason in result.stderr, (name,result.stderr)
    return len(examples)


def check(tmp, sanitize):
    rust = tmp / "stock"
    sp.run([os.getenv("RUSTC","rustc"), "--edition=2021", "-O", HERE / "stock.rs", "-o", rust], check=True)
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", SOURCE, "transfer_trace", "vive_transfer"]))
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    exe = tmp / "native"
    sp.run([os.getenv("CC","cc"), "-O2", "-std=c11", *flags, "-I", tmp, "-I", BIN.parents[2] / "runtime",
            HERE / "audit.c", "-o", exe], check=True)
    cube = list(cases())
    trials = []
    for row,case in zip(invoke(rust,cube),cube,strict=True):
        ok, h, count, drops = model(case,-1)
        assert ok and list(map(int,row.split())) == [h,*(x[2] for x in drops)], (case,row,h,drops)
        trials.extend((case,deny) for deny in range(-1,count+1))
    refs = 0
    for i,(row,(case,deny)) in enumerate(zip(invoke(exe,[(*case,d) for case,d in trials]),trials,strict=True)):
        ok,h,count,drops = model(case,deny)
        pieces = row.split()
        assert list(map(int,pieces[:3])) == [int(ok),h,count], (case,deny,row,h,count)
        assert [tuple(map(int,x.split(","))) for x in pieces[3:]] == drops, (case,deny,row,drops)
        if i % 211 == 0 or (deny == -1 and case[1:3] == (0,0)):
            extra = ["--deny-allocation",str(deny)] if deny >= 0 else []
            ref = sp.check_output([BIN / "nativeC", "reference", SOURCE, "transfer_trace", *map(str,case),
                                   *extra, "--fuel", "1500000"])
            assert json.loads(ref) == {"status":"ok" if ok else "err","result":h if ok else None}, (case,deny,ref)
            refs += 1
    summary, = invoke(exe,[(*case,d) for case,d in trials],"--summary")
    initial, moved, read, grown, denied, reused = map(int,summary.split())
    assert initial and moved and read == initial + moved and grown and denied
    assert reused == 2 * sum(case[5] == 3 for case in cube)
    print(initial,"original payloads,",moved,"resident moves,",read,"takes,",grown,"relocations,",denied,"refused grows")
    print(reused, "append donors refilled in their original backing")
    print(len(cube),"stock VecDeque histories,",len(trials),"native allocation and settlement histories,",
          refs,"Reference executions,",refusals(tmp),"type-checker refusals",flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp),parser.parse_args().sanitize)
