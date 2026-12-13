"""Exercise shrinking on original owners, holes in wrapped storage and refused replacements."""
import argparse
from collections import deque
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1];BIN=CORE/".lake/build/bin"
MAX=(1<<64)-1
FAMILIES={
    "vector": ("Vector", "import std.owned_vector (Vector, vector_init, vector_capacity, vector_push, vector_pop, "
                        "vector_shrink_to, vector_shrink_to_fit)"),
    "heap": ("BinaryHeap", "import std.heap_storage (BinaryHeap, heap_init, heap_capacity, heap_push, heap_pop, "
                          "heap_shrink_to, heap_shrink_to_fit)"),
    "deque": ("Deque", "import std.owned_deque (Deque, deque_init, deque_capacity, deque_push_front, deque_push_back, "
                       "deque_pop_front)\nimport std.deque_shrink (deque_shrink_to, deque_shrink_to_fit)"),
}


def fixture(tmp,kind,payload="owner"):
    typ,imports=FAMILIES[kind];table=f"{typ}<{payload}>"
    text=(HERE/"trace.vive.in").read_text()
    push=(f"call {kind}_push<{payload}> q item -> pushed retained" if kind!="deque" else
          f"lt i front -> left right\nleft:\n  call deque_push_front<{payload}> q item -> pushed retained\n"
          f"right:\n  call deque_push_back<{payload}> q item -> pushed retained")
    owned=payload=="owner"
    pop=kind+("_pop_front" if kind=="deque" else "_pop")
    parts=dict(IMPORTS=imports,TYPE=table,CAPACITY=f"{kind}_capacity<{payload}>",INIT=f"{kind}_init<{payload}>",PUSH=push,
               FIT=f"{kind}_shrink_to_fit<{payload}>",SHRINK=f"{kind}_shrink_to<{payload}>",POP=f"{pop}<{payload}>",
               ITEM_LOCALS="tail:word item:owner" if owned else "item:word",
               NEW_ITEM="xor tail i 90\n  owner.from item i tail else discard" if owned else "set item i",
               READ_TAG="owner.load tag item 0 else bad_item" if owned else "set tag item",
               BAD_ITEM="bad_item:\n  drop item\n  jump discard\n" if owned else "")
    for k,v in parts.items():text=text.replace("@"+k+"@",v)
    src=tmp/(kind+".vive");src.write_text(text)
    return src


def model(kind,case,deny):
    initial,n,front,floor,fit=case
    cap=(1<<(initial-1).bit_length()) if kind=="deque" and initial else initial
    attempts=0
    def alloc():
        nonlocal attempts
        i=attempts;attempts+=1
        return None if i==deny else i
    live={}
    ok=not cap or alloc() is not None
    if ok:
        for tag in range(n):
            ident=alloc()
            if ident is None:
                ok=False;break
            live[tag]=(ident,16,tag)
    if not ok:return (0,0,attempts),list(live.values()),0,None
    lower=n if fit else max(n,floor)
    target=(1<<(lower-1).bit_length()) if kind=="deque" and lower else lower
    change=target<cap
    accepted=not change or not target or alloc() is not None
    after=target if change and accepted else cap
    order=list(reversed(range(n)))
    if kind=="deque":order=list(reversed(range(min(front,n))))+list(range(min(front,n),n))
    h=(7*33+int(accepted))*33+1
    for tag in order:h=(h*33+tag)&MAX
    return (1,h,attempts),[live[tag] for tag in order],after,accepted


def custody(tmp,kind):
    typ,imports=FAMILIES[kind];q=typ+"<Ticket>"
    src=tmp/"custody.vive"
    base=f"{imports}\nresource Ticket data:owner\nproc probe in q:{q} floor:word ok = err =\n"
    for suffix,param in (("to"," floor"),("to_fit","")):
        call=f"  call {kind}_shrink_{suffix}<Ticket> q{param} -> ok_ no\n"
        src.write_text(base+call+"ok_:\n  return ok\nno:\n  return err\nend\n")
        sp.run([BIN/"vive","check",src],check=True,stdout=sp.DEVNULL)
        src.write_text(base+f"  locals view:ref<{q}>\n  ref.local view q\n"+call+
                       "ok_:\n  drop view\n  return ok\nno:\n  drop view\n  return err\nend\n")
        r=sp.run([BIN/"vive","check",src],capture_output=True,text=True)
        assert r.returncode==1 and "live read span or reference" in r.stderr,(kind,suffix,r.stderr)


def rows(exe,data):
    text="".join(" ".join(map(str,c))+"\n" for c in data)
    return sp.check_output([exe],input=text,text=True).splitlines()


def check(tmp,sanitize):
    stock=tmp/"stock";sp.run([os.environ.get("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",stock],check=True)
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    for family,kind in enumerate(FAMILIES):
        custody(tmp,kind);src=fixture(tmp,kind)
        (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",src,"shrink_trace","vive_shrink_trace"]))
        exe=tmp/kind;sp.run([os.environ.get("CC","cc"),"-O2","-std=c11",*flags,"-I",CORE/"runtime","-I",tmp,HERE/"audit.c","-o",exe],check=True)
        cases=set()
        for initial in (0,1,4,7,16):
            for n in {0,1 if initial else 0,initial//2,initial}:
                fronts={0,n//2,n} if kind=="deque" else {0}
                for front,floor in product(fronts,{0,1,n,initial//2,initial,initial+1,MAX}):
                    cases.add((initial,n,front,floor,0));cases.add((initial,n,front,0,1))
        cases=sorted(cases);stockvals=rows(stock,[(family,*c) for c in cases])
        for c,line in zip(cases,stockvals,strict=True):
            assert int(line)==model(kind,c,-1)[0][1],(kind,c,line)
        trials=[(c,report,-1) for c in cases for report in (0,1)]
        for c in cases:
            if c[0]==16 and c[1] in (0,1,8) and c[2] in (0,c[1]//2) and ((c[3],c[4]) in ((0,1),(4,0),(MAX,0))):
                total=model(kind,c,-1)[0][2]
                trials.extend((c,report,d) for d,report in product(range(total+1),(0,1)))
        native=rows(exe,[(*c,obs,d) for c,obs,d in trials]);refs=releases=denied=0
        for ix,((c,report,d),line) in enumerate(zip(trials,native,strict=True)):
            hdr,events,cap,accepted=model(kind,c,d);words=line.split()
            code,digest,attempts=hdr
            expected=cap if code and report else digest
            assert tuple(map(int,words[:3]))==(code,expected,attempts),(kind,c,report,d,hdr,words[:3],cap)
            actual=[tuple(map(int,x.split(","))) for x in words[3:]]
            assert (actual==events if code else sorted(actual)==sorted(events)),(kind,c,d,actual,events)
            releases+=len(actual);denied+=accepted is False
            if ix%41==0 or c==(16,8,4,0,1) and report==0 and d>=0:
                deny_args=["--deny-allocation",str(d)] if d>=0 else []
                res=json.loads(sp.check_output([BIN/"nativeC","reference",src,"shrink_trace",*map(str,(*c,report)),
                                                *deny_args,"--fuel","2000000"]))
                assert res==dict(status="ok" if code else "err",result=expected if code else None),(kind,c,res)
                refs+=1
        print(kind,len(cases),"stock comparisons;",len(trials),"native histories;",refs,"Reference;",
              releases,"original payload observations;",denied,"resize-refusal observations; two mandatory and two loan checks")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:check(Path(tmp),ap.parse_args().sanitize)
