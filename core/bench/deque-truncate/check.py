"""Check suffix disposal order, capacity reuse, allocation refusal and source ownership."""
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
SOURCE = HERE / "suffix.vive"
MASK = 2**64 - 1


def cases():
    for n in (0, 1, 2, 3, 5, 8, 13, 17, 31):
        bounds = {0, 1, n // 2, max(0, n-1), n, n+1, MASK}
        for pivot, keep, mode in product(sorted({0, min(1,n), n//2, max(0,n-1), n}), sorted(bounds), range(4)):
            yield n, pivot, keep, mode


def model(case, denied):
    n, pivot, keep, mode = case
    attempts, events, ring = 1, [], []
    if denied == 0:
        return False, 0, attempts, events
    h = 7

    def insert(id, front):
        nonlocal attempts
        token = (attempts,16,id)
        attempts += 1
        if token[0] == denied:
            return False
        ring.insert(0 if front else len(ring), token)
        return True

    def finish(ok):
        nonlocal h
        while ring:
            token = ring.pop()
            events.append(token)
            h = ((h * 33 + token[2]) * 33 + (token[2] ^ 90)) & MASK
        return ok, h if ok else 0, attempts, events

    for i in range(n):
        if not insert(pivot-i-1 if i<pivot else i, i<pivot):
            return finish(False)
    if mode != 1:
        events.extend(ring[keep:])
        del ring[keep:]
    if mode in (1,2):
        events.extend(ring)
        ring.clear()
    h = h*33 + len(ring)
    if not insert(n,False) or not insert(n+1,True):
        return finish(False)
    return finish(True)


def rows(exe, cases, *args):
    return sp.check_output([exe,*args],input="".join(" ".join(map(str,x))+"\n" for x in cases),text=True).splitlines()


def refusals(tmp):
    module = os.path.relpath(CORE/"std/owned_deque.vive",tmp)
    examples = {
        "mandatory": ("resource Held box:owner\nproc bad in ring:Deque<Held> at:word ok = err =\n"
                      "  call deque_truncate<Held> ring at ?\n  return ok\nend", "no implicit disposer"),
        "borrow": ("proc bad in ring:Deque<word> ok = err =\n  locals view:ref<Deque<word>> value:ref<word>\n"
                   "  ref.local view ring\n  call deque_front<word> view value else empty\n"
                   "  call deque_clear<word> ring -> yes no\nyes:\n  drop value\n  drop view\n  return ok\n"
                   "no:\n  drop value\nempty:\n  drop view\n  return err\nend", "has a live read span or reference"),
    }
    for name,(body,reason) in examples.items():
        source = tmp/(name+".vive")
        source.write_text(f"import {module}\n{body}\n")
        proc = sp.run([BIN/"vive","check",source],capture_output=True,text=True)
        assert proc.returncode == 1 and reason in proc.stderr, (name,proc.stderr)
    return len(examples)


def check(tmp, sanitize):
    native, stock = tmp/"native", tmp/"stock"
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",stock],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",SOURCE,"suffix_trace","vive_suffix"]))
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,"-I",tmp,"-I",CORE/"runtime",HERE/"audit.c","-o",native],check=True)
    cube = list(cases())
    trials = []
    for case,row in zip(cube,rows(stock,cube),strict=True):
        ok,h,attempts,events = model(case,-1)
        assert ok and list(map(int,row.split())) == [h,*(x[2] for x in events)], (case,row)
        trials.extend([(*case,d) for d in range(-1,attempts+1)])
    refs = 0
    for i,(case,row) in enumerate(zip(trials,rows(native,trials),strict=True)):
        ok,h,attempts,events = model(case[:-1],case[-1])
        got,value,allocs,*tokens = row.split()
        assert (int(got),int(value),int(allocs)) == (ok,h,attempts), (case,row)
        assert [tuple(map(int,x.split(","))) for x in tokens] == events, (case,row,events)
        if i % 199 == 0 or (case[0:3] == (5,2,1) and case[-1] == -1):
            deny = ["--deny-allocation",str(case[-1])] if case[-1]>=0 else []
            out = sp.check_output([BIN/"nativeC","reference",SOURCE,"suffix_trace",*map(str,case[:-1]),*deny,
                                   "--fuel","1200000"])
            assert json.loads(out) == dict(status="ok" if ok else "err",result=h if ok else None), (case,out)
            refs += 1
    summary, = rows(native,trials,"--summary")
    put,take,reset = map(int,summary.split())
    assert put == take and reset
    print(len(cube),"Rust release sequences,",len(trials),"native failure histories,",refs,"Reference,",
          refusals(tmp),"checker refusals,",put,"original payloads,",reset,"observed clear refills at zero")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as d:
        check(Path(d),parser.parse_args().sanitize)
