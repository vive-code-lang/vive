"""Compare HashSet::replace to Rust and audit which original key occupies each dense slot."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "hash-storage"))
from hash_backing import BACKING
BIN=CORE/".lake/build/bin"
MASK=2**64-1


def input_rows(exe,cases):
    return sp.check_output([exe],input="".join(" ".join(map(str,c))+"\n" for c in cases),text=True).splitlines()


class Refusal(Exception):
    pass


def model(case,deny):
    n,reserve,hole,base,stride,rounds=case
    attempts=0
    created=[]                    # (physical allocation ordinal, payload head)
    transitions=[]
    slots=[]                      # occupied slots contain (head, allocation ordinal)
    free=[]
    backing = BACKING["set"]
    cap = backing.reserve(reserve)

    def allocate():
        nonlocal attempts
        ordinal=attempts
        attempts+=1
        if ordinal==deny:
            raise Refusal
        return ordinal

    def make(tag):
        ordinal=allocate()
        created.append((ordinal,16,tag))
        return tag,ordinal

    def change(op,i,item):
        transitions.append(f"{op}{i},{item[1]}")

    def locate(tag):
        return next((i for i,item in enumerate(slots) if item and item[0]==tag),None)

    def insert(item):
        nonlocal cap
        if free:
            i=free.pop()
            slots[i]=item
        else:
            if len(slots)==cap:
                allocate()
                allocate()
                # Dense growth preserves each occupied slot. Only the inserted
                # key creates a new ownership transition.
                cap = backing.grow(cap)
            i=len(slots)
            slots.append(item)
        change("+",i,item)

    counters={"replaced":0,"refused":0,"inserted":0,"reused":0}
    try:
        if cap:
            allocate()
            allocate()
        for i in range(n):
            insert(make(i*2))
        if hole<n:
            make(hole*2)
            change("-",hole,slots[hole])
            slots[hole]=None
            free.append(hole)
        h=7
        tag=base
        for _ in range(rounds):
            incoming=make(tag)
            i=locate(tag)
            if i is None:
                try:
                    reuse=bool(free)
                    insert(incoming)
                    kind=1
                    counters["inserted"]+=1
                    counters["reused"]+=int(reuse)
                except Refusal:                # insertion returns the incoming owner
                    kind=3
                    counters["refused"]+=1
            else:
                change("-",i,slots[i])
                change("+",i,incoming)
                slots[i]=incoming
                kind=2
                counters["replaced"]+=1
            h=((h*33+kind)*33+tag)&MASK
            tag=(tag+stride)&MASK
        live=[(i,item) for i,item in enumerate(slots) if item]
        h=((h*33+len(live))*33+sum(item[0] for _,item in live))&MASK
        for i,item in live:
            change("-",i,item)
        ok=1
    except Refusal:                            # initial storage or key construction failed
        ok,h=0,0
    return (ok,h,attempts),created,transitions,counters


def refusals(tmp):
    imp="import "+os.path.relpath(CORE / "std/owned_hash_set.vive", tmp.resolve())+"\n"
    examples=[
        ("proc bad in set:HashSet<owner> key:owner ok set err set\n"
         "  locals returned:HashSetReturned<owner>\n"
         "  call set_replace<owner> set key returned -> inserted result\n"
         "inserted:\n  return ok\nresult:\n  drop key\n  fault\nend\n","'key' is not definitely live"),
        ("proc bad in returned:HashSetReturned<owner> ok - err -\n"
         "  locals one:owner two:owner\n"
         "  call set_replace_result<owner> returned one -> first first\n"
         "first:\n  call set_replace_result<owner> returned two -> second second\n"
         "second:\n  fault\nend\n","'returned' is not definitely live"),
        ("proc bad in one:owner kind:word result?:HashSetReturned<owner> ok result err one kind\n"
         "  pack result kind one\n  return ok\nend\n","private"),
    ]
    for i,(program,message) in enumerate(examples):
        f=tmp/f"bad{i}.vive";f.write_text(imp+program)
        got=sp.run([BIN/"vive","check",f],text=True,capture_output=True)
        assert got.returncode==1 and message in got.stderr,(i,got.stderr)
    return len(examples)


def check(tmp,sanitize):
    negative=refusals(tmp)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",HERE/"probe.vive","set_replace_trace","vive_set_replace"]))
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",tmp/"stock"],check=True)
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,"-I",tmp,"-I",CORE/"runtime",HERE/"audit.c","-o",tmp/"native"],check=True)
    cases={(n,r,h,b,s,t) for n in (0,1,4,5,8) for r,h,b,s,t in product((0,5),{0,n//2,n},{0,1,n*2,MASK},(0,1,2,MASK),(0,1,5))}
    denied_cases=[(4,0,4,1,2,6),(4,0,2,8,0,5),(8,5,8,10,1,6),(0,0,0,0,1,7),(5,0,0,MASK,1,5)]
    cases=sorted(cases|set(denied_cases))
    good=dict(zip(cases,map(int,input_rows(tmp/"stock",cases)),strict=True))
    histories=[(*c,-1) for c in cases]
    for c in denied_cases:
        histories.extend((*c,d) for d in range(model(c,-1)[0][2]+2))
    output=iter(input_rows(tmp/"native",histories))
    total_addresses=total_moves=refs=0
    totals={k:0 for k in ("inserted","replaced","refused","reused")}
    for j,full in enumerate(histories):
        c,deny=full[:-1],full[-1]
        result,events,changes,counts=model(c,deny)
        line,slots=next(output),next(output).split()
        ok,h,attempts,*released=line.split()
        assert tuple(map(int,(ok,h,attempts)))==result,(full,line,result)
        assert sorted(tuple(map(int,e.split(","))) for e in released)==sorted(events),(full,line,events)
        assert slots==changes,(full,slots,changes)
        if deny<0:
            assert good[c]==result[1]
        total_addresses+=len(events)
        total_moves+=len(changes)
        for k,v in counts.items():
            totals[k]+=v
        if j%67==0 or deny>=0:
            policy=["--deny-allocation",str(deny)] if deny>=0 else []
            answer=json.loads(sp.check_output([BIN/"nativeC","reference",HERE/"probe.vive","set_replace_trace",*map(str,c),*policy,"--fuel","5000000"]))
            assert answer==dict(status="ok" if result[0] else "err",result=result[1] if result[0] else None),(full,answer,result)
            refs+=1
    assert next(output,None) is None and all(totals.values())
    print(len(cases),"stock Rust;",len(histories),"native histories;",refs,"Reference;",total_addresses,
          "original owner histories;",total_moves,"physical slot transitions;",negative,"checker refusals;",totals)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory),p.parse_args().sanitize)
