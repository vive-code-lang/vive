"""Check sparse destruction against original owner identities, including cross-table moves."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]


def model(cap,mask,mode,deny):
    attempts=0
    def allocate():
        nonlocal attempts
        value=attempts
        attempts+=1
        return value if value!=deny else None
    src,dst={},{}
    events=[]
    ready=not cap or (allocate() is not None and allocate() is not None)
    if ready:
        for i in range(cap):
            if mask>>i & 1:
                owner=allocate()
                if owner is None:
                    ready=False
                    break
                src[i]=(owner,16,i)
    if ready:
        for i in sorted(list(src)):
            if mode==1:
                events.append(src.pop(i))
            elif mode==2 or mode==3 and i%2==0:
                dst[cap-1-i]=src.pop(i)
    h=33*len(src)+len(dst) if ready else 0
    for table in (src,dst):
        events.extend(table[i] for i in sorted(table,reverse=True))
    return (int(ready),h,attempts),events


def check(tmp, sanitize):
    bins=CORE/".lake/build/bin"
    src=HERE/"drop.vive"
    (tmp/"unit.c").write_bytes(sp.check_output([bins/"nativeC","export",src,"drop_slots","vive_drop_slots"]))
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    exe=tmp/"check"
    sp.run([os.environ.get("CC","cc"),"-O2","-std=c11",*flags,"-I",CORE/"runtime","-I",tmp,HERE/"audit.c","-o",exe],check=True)
    cases=[(cap,mask,mode,-1) for cap in (0,1,2,4,8) for mask,mode in product(range(1<<cap),range(4))]
    for cap in (1,4,8):
        for mask in (0,1,(1<<cap)-1):
            total=model(cap,mask,2,-1)[0][2]
            cases.extend((cap,mask,2,deny) for deny in range(total+1))
    raw="".join(" ".join(map(str,r))+"\n" for r in cases)
    lines=sp.check_output([exe],input=raw,text=True).splitlines()
    refs=releases=failures=0
    for ix,(case,line) in enumerate(zip(cases,lines,strict=True)):
        hdr,events=model(*case)
        xs=line.split()
        assert tuple(map(int,xs[:3]))==hdr and [tuple(map(int,x.split(","))) for x in xs[3:]]==events,(case,line,hdr,events)
        releases+=len(events);failures+=not hdr[0]
        cap,mask,mode,d=case
        if ix%31==0 or d>=0 and cap==4:
            policy=["--deny-allocation",str(d)] if d>=0 else []
            r=json.loads(sp.check_output([bins/"nativeC","reference",src,"drop_slots",str(cap),str(mask),str(mode),
                                         *policy,"--fuel","500000"]))
            assert r==dict(status="ok" if hdr[0] else "err",result=hdr[1] if hdr[0] else None),(case,r)
            refs+=1
    print(len(cases),"native histories;",refs,"Reference;",releases,"ordered original owner releases;",failures,"allocation refusals")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp),ap.parse_args().sanitize)
