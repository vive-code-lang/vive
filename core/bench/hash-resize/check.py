"""Compare checked resizing with Rust and follow the original owners through allocation refusal."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "hash-storage"))
from client import BIN, CORE, prepare, prepare_owners
from hash_backing import BACKING

MAX = (1 << 64) - 1
WORDS = """set i 0
query:
  le i count else finish
  set key i
  call @CONTAINS@ table key present else bad_query
  drop key
  mul h h 33
  add h h present
  drop present
  add i i 1
  jump query
bad_query:
  drop key
  jump discard"""


def source(tmp, kind, owned):
    src = (prepare_owners if owned else prepare)(tmp, kind)
    value = "owner" if owned else "word"
    ty = f"<word,{value}>" if kind == "map" else f"<{value}>"
    text = (HERE / "trace.vive.in").read_text().replace("@OBSERVE@", "jump finish" if owned else WORDS)
    names = dict(TABLE=("HashMap" if kind == "map" else "HashSet")+ty,
                 FILL="fill_owners" if owned else "put_range", CUT="cut_owners" if owned else "remove_range")
    names.update({k:kind+"_"+name+ty for k,name in
                  (("INIT","init"),("LEN","len"),("CAP","capacity_ref"),("RESERVE","reserve"),
                   ("SHRINK","shrink_to"),("FIT","shrink_to_fit"),("CONTAINS","contains"))})
    for key, word in names.items():
        text = text.replace("@"+key+"@",word)
    with src.open("a") as f:
        f.write("\n"+text)
    return src


def model(kind, case, owned, deny):
    reserve, n, holes, mode, bound = case
    tried = 0
    events = []
    live = set()

    def alloc():
        nonlocal tried
        ordinal = tried
        tried += 1
        return ordinal if ordinal != deny else None

    def backing():
        return all(alloc() is not None for _ in range(BACKING[kind].allocations))

    def owner(tag):
        ordinal = alloc()
        if ordinal is None:
            return False
        events.append((ordinal,16,tag))
        return True

    def failed():
        return (0,0,tried),events,None,None

    cap = BACKING[kind].reserve(reserve)
    if cap and not backing():
        return failed()
    for i in range(n):
        if owned and not owner(i):
            return failed()
        if len(live) == cap:
            if not backing():
                return failed()
            cap = BACKING[kind].grow(cap)
        live.add(i)
    if holes:
        for i in range(0,n,2 if holes == 1 else 1):
            if owned and kind == "set" and not owner(i):
                return failed()
            live.remove(i)
    target, success = cap, True
    if mode == 0:
        success = bound != MAX
        if success and len(live)+bound > cap:
            target = BACKING[kind].reserve(len(live)+bound)
    elif mode == 2 or bound < cap:
        target = BACKING[kind].reserve(max(len(live),bound if mode == 1 else 0))
    if success and target and target != cap:
        success = backing()
    h = 7
    fields = [int(success),1,len(live)]
    if not owned:
        fields += [int(i in live) for i in range(n+1)]
    for x in fields:
        h = (h*33+x) & MAX
    return (1,h,tried),events,success,target if success else cap


def run_rows(exe, rows):
    return sp.check_output([exe],input="".join(" ".join(map(str,r))+"\n" for r in rows),text=True).splitlines()


def custody(tmp, kind):
    stem = "HashMap<word,Duty>" if kind == "map" else "HashSet<Resident>"
    args = "<word,Duty>" if kind == "map" else "<Resident>"
    path = os.path.relpath(CORE / f"std/owned_hash_{kind}.vive", tmp.resolve())
    for name in ("reserve","shrink_to","shrink_to_fit"):
        extra = "" if name == "shrink_to_fit" else " n"
        base = f"import {path}\nresource Duty payload:owner\nrecord Resident tag:word payload:owner\nproc resize in t:{stem} n:word ok = err =\n"
        op = f"  call {kind}_{name}{args} t{extra} -> done miss\n"
        text = base+op+"done:\n  return ok\nmiss:\n  return err\nend\n"
        test = tmp / f"{kind}-{name}.vive"
        test.write_text(text)
        sp.run([BIN/"vive","check",test],check=True,stdout=sp.DEVNULL)
        if kind == "set":
            # A buffer is disposable but has no structural key. Isolate the key
            # refusal from the independent disposal requirement of a rehash.
            test.write_text(text.replace("HashSet<Resident>","HashSet<buffer<word>>")
                            .replace(args,"<buffer<word>>"))
            unkeyed=sp.run([BIN/"vive","check",test],text=True,capture_output=True)
            assert unkeyed.returncode==1 and "does not satisfy the key bound" in unkeyed.stderr,unkeyed.stderr
        text = (base+f"  locals root:ref<{stem}>\n  ref.local root t\n"+op+
                "done:\n  drop root\n  return ok\nmiss:\n  drop root\n  return err\nend\n")
        test.write_text(text)
        denied = sp.run([BIN/"vive","check",test],text=True,capture_output=True)
        assert denied.returncode == 1 and "live read span or reference" in denied.stderr,denied.stderr


def run(tmp, sanitize):
    rust = tmp / "stock"
    sp.run([os.environ.get("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",rust],check=True)
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    for family,kind in enumerate(("map","set")):
        custody(tmp,kind)
        for owned in (False,True):
            src = source(tmp,kind,owned)
            (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",src,"resize_trace","vive_resize_trace"]))
            exe = tmp / "native"
            sp.run([os.environ.get("CC","cc"),"-std=c11","-O2",*flags,"-I",CORE/"runtime","-I",tmp,
                    HERE/"audit.c","-o",exe],check=True)
            counts = (0,1,4,9) if owned else (0,1,4,7,13)
            reserves = (0,17) if owned else (0,5,17,33)
            modes = [(m,b) for m in (0,1) for b in (0,1,3,8,17,40,MAX)]+[(2,0)]
            cases = [(r,n,h,m,b) for r,n,h,(m,b) in product(reserves,counts,range(3),modes)]
            if not owned:
                answers=run_rows(rust,[(family,*c) for c in cases])
                assert len(answers)==len(cases)
                for c,line in zip(cases,answers,strict=True):
                    expected,_,_,_=model(kind,c,False,-1)
                    assert int(line)==expected[1],(kind,c,line,expected)
            trials=[(c,-1) for c in cases]
            for c in cases:
                r,n,h,m,b=c
                if r in (0,17) and n in (4,9,13) and h==1 and (m,b) in ((0,40),(1,1),(2,0)):
                    count=model(kind,c,owned,-1)[0][2]
                    trials.extend((c,d) for d in range(count+1))
            lines=run_rows(exe,[(*c,d) for c,d in trials]); releases=refs=refusals=setup=0
            for i,((c,d),line) in enumerate(zip(trials,lines,strict=True)):
                hdr,events,success,_=model(kind,c,owned,d)
                data=line.split()
                assert tuple(map(int,data[:3]))==hdr,(kind,owned,c,d,hdr,data[:3])
                observed=[tuple(map(int,v.split(","))) for v in data[3:]]
                assert sorted(observed)==sorted(events),(kind,owned,c,d,observed,events)
                releases+=len(observed); refusals+=success is False; setup+=not hdr[0]
                if i%67==0 or c==(17,4,1,0,40) and d>=0:
                    policy=["--deny-allocation",str(d)] if d>=0 else []
                    actual=json.loads(sp.check_output([BIN/"nativeC","reference",src,"resize_trace",*map(str,c),
                                                      *policy,"--fuel","3000000"]))
                    assert actual==dict(status="ok" if hdr[0] else "err",result=hdr[1] if hdr[0] else None),(kind,c,d,actual,hdr)
                    refs+=1
            print(kind,"owners" if owned else "words",len(cases) if not owned else 0,"Rust;",len(trials),"native;",
                  refs,"Reference;",releases,"original releases;",refusals,"resize refusals;",setup,"setup failures")
        print(kind,"three mandatory-value clients" if kind=="map" else "three owned-key clients and three rejected unkeyed clients",
              "and three live-loan rejections")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp),parser.parse_args().sanitize)
