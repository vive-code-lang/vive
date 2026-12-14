"""Check Rust behavior and the backing allocations before, during and after clear."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

from client import BIN,CORE,HERE,prepare
from hash_backing import BACKING
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls, native_rows

M = (1<<64)-1


def allocation_count(kind,r,n,refill):
    room=BACKING[kind].reserve(r)
    allocations=BACKING[kind].initial_allocations(room)
    for needed in (n,refill):
        while room<needed:
            room=BACKING[kind].grow(room)
            allocations+=BACKING[kind].allocations
    return allocations


def digest(n,holes,refill):
    remaining=n if holes==0 else n//2 if holes==1 else 0
    h=7
    for v in [1,remaining==0,remaining,1,1,0,refill==0,refill,
              *(int(i<refill) for i in range(max(n,refill)+1))]:
        h=(h*33+v)&M
    return h


def negative(tmp, kind):
    typ = "HashMap<word,Duty>" if kind=="map" else "HashSet<Duty>"
    params = "<word,Duty>" if kind=="map" else "<Duty>"
    lib = f"std.owned_hash_{kind} (Hash{kind.title()}, {kind}_clear)"
    for label,decl,body,message in [
        ("mandatory",typ,"", "no implicit disposer"),
        ("loan",typ.replace("Duty","word"),"  locals root:ref<"+typ.replace("Duty","word")+">\n  ref.local root table\n","live read span or reference"),
    ]:
        path=tmp/(kind+"-"+label+".vive")
        args=params if label=="mandatory" else params.replace("Duty","word")
        release="  drop root\n" if label=="loan" else ""
        path.write_text(f"import {lib}\nresource Duty payload:owner\nproc illegal in table:{decl} ok table err table\n{body}"
                        f"  call {kind}_clear{args} table -> done failed\ndone:\n{release}  return ok\nfailed:\n{release}  return err\nend\n")
        x=sp.run([BIN/"vive","check",path],capture_output=True,text=True)
        assert x.returncode==1 and message in x.stderr,(kind,label,x.stderr)


def check(tmp, sanitize):
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    stock=tmp/"stock"
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",stock],check=True)
    for family,kind in enumerate(("map","set")):
        source=prepare(tmp,kind)
        negative(tmp,kind)
        counts=range(0,14)
        for proc,symbol,name,extra in (("word_trace","vive_hash_trace","words",[]),("capacity_only","vive_capacity","capacity",["-DCAP_ONLY"])):
            (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",source,proc,symbol]))
            sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,*extra,"-I",CORE/"runtime","-I",tmp,
                    HERE/"audit.c","-o",tmp/name],check=True)
        reserves=(*counts,17,33)
        cap_rows=native_rows(tmp/"capacity",[(r,0,0,0,-1) for r in reserves])
        for r,line in zip(reserves,cap_rows,strict=True):
            assert tuple(map(int,line.split()))==(1,BACKING[kind].reserve(r),BACKING[kind].initial_allocations(r)),(kind,r,line)
        cases=set()
        for r in reserves:
            limit=BACKING[kind].reserve(r)
            cases.update((r,n,holes,refill) for n,holes,refill in product(
                {0,1,limit//2,limit,limit+1},range(3),{0,1,max(0,limit-1),limit,limit+1}))
        cases=sorted(cases)
        valid=native_rows(stock,[(family,*case) for case in cases])
        trials=[(case,-1) for case in cases]
        for case,line in zip(cases,valid,strict=True):
            r,n,holes,refill=case
            assert int(line)==digest(n,holes,refill),(kind,case,line)
            if holes==2 and n in (0,BACKING[kind].reserve(r)) and refill in (BACKING[kind].reserve(r),BACKING[kind].reserve(r)+1):
                trials.extend((case,j) for j in range(allocation_count(kind,r,n,refill)+1))
        native=native_rows(tmp/"words",[(*case,deny) for case,deny in trials])
        denials=0
        samples=[]
        for i,((case,deny),line) in enumerate(zip(trials,native,strict=True)):
            r,n,holes,refill=case
            allocs=allocation_count(kind,r,n,refill)
            ok=deny<0 or deny>=allocs
            want=(int(ok),digest(n,holes,refill) if ok else 0,allocs if ok else deny+1)
            assert tuple(map(int,line.split()))==want,(kind,case,deny,line,want)
            denials+=not ok
            if i%83==0 or r in (0,7) and deny>=0:
                samples.append(Call("word_trace", case, want[1] if ok else None, deny=deny, fuel=5_000_000))
        refs=len(check_calls(source,samples,CORE))
        print(kind,len(cases),"stock comparisons;",len(trials),"native histories;",refs,"Reference;",
              denials,"injected backing failures;",len(reserves),"capacity boundaries; 2 rejected clients")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as directory:check(Path(directory),ap.parse_args().sanitize)
