"""Follow client owner addresses across holes, clear, refill and allocation refusal."""
import argparse
from itertools import product
import os
from pathlib import Path
import json
import subprocess as sp
import tempfile

from client import BIN,CORE,HERE,prepare_owners
from check import cap,rows


def model(kind,case,deny):
    reserve,n,holes,refill=case
    room=cap(kind,reserve)
    attempts=0
    live={}
    groups=[]

    def allocate():
        nonlocal attempts
        ordinal=attempts
        attempts+=1
        return None if ordinal==deny else ordinal

    def backing():
        return all(allocate() is not None for _ in range(1 if kind=="map" else 2))

    def fill(count):
        nonlocal room
        for tag in range(count):
            owner=allocate()
            if owner is None:return False
            if len(live)==room:
                if not backing():
                    groups.append([(owner,16,tag)])
                    return False
                room*=2 if kind=="map" else 4
            live[tag]=owner
        return True

    def clear():
        if live:groups.append([(owner,16,tag) for tag,owner in live.items()])
        live.clear()

    ok=backing() and fill(n)
    if ok and holes:
        for tag in range(0,n,2 if holes==1 else 1):
            query=allocate() if kind=="set" else -1
            if query is None:
                ok=False;break
            groups.append([(live.pop(tag),16,tag)])
            if kind=="set":groups.append([(query,16,tag)])
    old=len(live)
    if ok:
        clear()
        ok=fill(refill)
    clear()
    return (int(ok),old*33*33+refill if ok else 0,attempts),groups


def check(tmp,sanitize):
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    for kind in ("map","set"):
        src=prepare_owners(tmp,kind)
        (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",src,"owner_trace","vive_hash_trace"]))
        sp.run([os.getenv("CC","cc"),"-std=c11","-O2",*flags,"-I",CORE/"runtime","-I",tmp,
                HERE/"audit.c","-o",tmp/"owners"],check=True)
        cases=list(product((0,5,9),(0,1,4,8),range(3),(0,1,4,8)))
        trials=[(case,-1) for case in cases]
        for case in cases:
            r,n,h,m=case
            if r==0 and h==1 and n in (4,8) and m in (4,8):
                total=model(kind,case,-1)[0][2]
                trials.extend((case,d) for d in range(total+1))
        obs=rows(tmp/"owners",[(*case,d) for case,d in trials])
        releases=denied=refs=0
        for i,((case,d),line) in enumerate(zip(trials,obs,strict=True)):
            hdr,groups=model(kind,case,d)
            words=line.split();assert tuple(map(int,words[:3]))==hdr,(kind,case,d,words,hdr)
            actual=[tuple(map(int,v.split(","))) for v in words[3:]]
            offset=0
            for group in groups:
                assert sorted(actual[offset:offset+len(group)])==sorted(group),(kind,case,d,actual,groups)
                offset+=len(group)
            assert offset==len(actual);releases+=offset;denied+=not hdr[0]
            if i%37==0 or d>=0 and case==(0,8,1,8):
                flags_=["--deny-allocation",str(d)] if d>=0 else []
                result=json.loads(sp.check_output([BIN/"nativeC","reference",src,"owner_trace",*map(str,case),*flags_,"--fuel","2500000"]))
                assert result==dict(status="ok" if hdr[0] else "err",result=hdr[1] if hdr[0] else None),(kind,case,d,result,hdr)
                refs+=1
        print(kind,len(trials),"native histories;",refs,"Reference;",releases,"original owner releases;",denied,"injected refusals")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as d:check(Path(d),ap.parse_args().sanitize)
