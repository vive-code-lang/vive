"""Compare complete and partial drains against Rust, including original owner releases."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

from subject import BIN, CORE, HERE, trace
from check import allocation_count, rows
from owners import model as owner_model


def digest(n,holes,take,refill):
    live = n if not holes else n//2 if holes==1 else 0
    h=7
    for v in (live,min(take,live),1,refill):h=33*h+v
    return h


def check(directory,sanitize):
    stock=directory/"stock"
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",stock],check=True)
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    cases=list(product((0,8,16),(0,1,5,8),range(3),(0,1,3,12),(0,3,8)))
    for index,family in enumerate(("map","set")):
        rust=rows(stock,[(index,*case) for case in cases])
        for (_r,n,holes,take,refill),v in zip(cases,rust,strict=True):
            assert int(v)==digest(n,holes,take,refill)
        for owned in (False,True):
            src=trace(directory,family,owned)
            unit=sp.check_output([BIN/"nativeC","export",src,"drain_trace","vive_hash_drain"])
            (directory/"unit.c").write_bytes(unit)
            exe=directory/"native"
            sp.run([os.getenv("CC","cc"),"-std=c11","-O2",*flags,"-I",CORE/"runtime","-I",directory,
                    HERE/"audit.c","-o",exe],check=True)
            trials=[(case,-1) for case in cases]
            for case in cases:
                r,n,holes,take,refill=case
                if r==0 and n in (5,8) and holes==1 and take in (1,12) and refill==8:
                    total=(owner_model(family,(r,n,holes,refill),-1)[0][2] if owned else allocation_count(family,r,n,refill))
                    trials.extend((case,i) for i in range(total+1))
            native=rows(exe,[(*case,d) for case,d in trials])
            refs=releases=refused=0
            for i,((case,d),line) in enumerate(zip(trials,native,strict=True)):
                r,n,holes,take,refill=case
                if owned:
                    (ok,_h,attempts),groups=owner_model(family,(r,n,holes,refill),d)
                else:
                    total=allocation_count(family,r,n,refill);ok=int(not 0<=d<total)
                    attempts=total if ok else d+1;groups=[]
                expected=digest(n,holes,take,refill) if ok else 0
                parts=line.split()
                assert tuple(map(int,parts[:3]))==(ok,expected,attempts),(family,owned,case,d,line,expected,attempts)
                events=[tuple(map(int,x.split(","))) for x in parts[3:]];j=0
                for group in groups:
                    assert sorted(events[j:j+len(group)])==sorted(group),(family,case,d,events,group)
                    j+=len(group)
                assert j==len(events)
                refused+=not ok;releases+=len(events)
                if i%97==0 or case==(0,8,1,1,8) and d>=0:
                    args=["--deny-allocation",str(d)] if d>=0 else []
                    result=json.loads(sp.check_output([BIN/"nativeC","reference",src,"drain_trace",
                                                       *map(str,case),*args,"--fuel","2500000"]))
                    assert result==dict(status="ok" if ok else "err",result=expected if ok else None),(family,owned,case,d,result)
                    refs+=1
            print(family,"owners" if owned else "words",len(rust) if not owned else 0,"stock;",
                  len(native),"native;",refs,"Reference;",releases,"original releases;",refused,"injected refusals",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:check(Path(tmp),ap.parse_args().sanitize)
