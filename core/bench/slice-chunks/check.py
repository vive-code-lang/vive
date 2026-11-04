"""Compare every yielded range and exact remainder to Rust's four shared chunk iterators."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/".lake/build/bin"
MASK=2**64-1


def invoke(exe,cases,*args):
    return sp.check_output([exe,*args],text=True,input="".join(" ".join(map(str,c))+"\n" for c in cases)).splitlines()


def refusals(tmp):
    imported="import "+os.path.relpath(CORE/"std/slice_chunks.vive",tmp)+"\n"
    common=("proc bad in data:slice<word> other:slice<word> width:word ok = err =\n"
            "  locals it:SliceChunksExact<word>@data rest:slice<word>\n"
            "  call slice_rchunks_exact<word> data width it else no_iter\n")
    end="\nfinish:\n  fault\nno_iter:\n  fault\n"
    programs=[
        (common+"  call slice_chunks_exact_remainder<word> other it rest -> finish finish"+end+"end\n","different view"),
        ("proc bad in vec:Vector<word> width:word ok = err =\n"
         "  locals data:slice<word> it:SliceChunksExact<word>@data\n"
         "  slice.open data vec 0 0 else no_data\n"
         "  call slice_chunks_exact<word> data width it else no_iter\n"
         "  drop data\n  fault\nno_data:\n  fault\nno_iter:\n  fault\nend\n",
         "live read span or reference"),
        (common.replace("rest:slice<word>","rest:slice<word> ordinary:SliceChunks<word>@data")+
         "  move it ordinary\n  fault"+end+"end\n","expected SliceChunksExact<word>, found SliceChunks<word>"),
    ]
    for i,(code,reason) in enumerate(programs):
        f=tmp/f"refusal{i}.vive";f.write_text(imported+code)
        r=sp.run([BIN/"vive","check",f],text=True,capture_output=True)
        assert r.returncode==1 and reason in r.stderr,(i,reason,r.stderr)
    return len(programs)


def check(tmp,sanitize):
    negative=refusals(tmp)
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",tmp/"stock"],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",HERE/"probe.vive","chunks_trace","vive_chunks"]))
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC","cc"),"-std=c11","-O2",*flags,"-I",tmp,"-I",CORE/"runtime",HERE/"audit.c","-o",tmp/"native"],check=True)
    cases=sorted({(n,f,l,w,k,bits) for n in (0,1,3,8,13) for f,l,w,k,bits in product(
        {0,1,n//2,n,MASK},{0,1,n//2,n,n+1,MASK},{0,1,2,3,n,n+1,MASK},range(4),(0,1,5,MASK))})
    expected=dict(zip(cases,invoke(tmp/"stock",cases),strict=True));histories=[(*c,-1) for c in cases]
    focus=[(8,0,8,3,k,5) for k in range(4)]+[(13,1,6,2,3,MASK)]
    for c in focus:
        histories.extend((*c,d) for d in range(c[0]+2))
    lines=iter(invoke(tmp/"native",histories));refs=0;views=0
    for j,c in enumerate(histories):
        n,f,length,width,kind,bits,denied=c
        calls=n+int(n>0);refused=0<=denied<calls
        stock=expected[c[:-1]].split() if not refused else ["0","0"]
        line=next(lines).split();regions=next(lines).split()
        assert line[:3]==[*stock[:2],str(denied+1 if refused else calls)],(c,line[:3],stock[:2])
        assert regions==stock[2:],(c,regions,stock)
        events=sorted(tuple(map(int,v.split(","))) for v in line[3:])
        assert events==[(i+1,16,i) for i in range(n) if not refused or i+1<denied],(c,events)
        views+=len(regions)
        if j%179==0 or denied>=0:
            policy=["--deny-allocation",str(denied)] if denied>=0 else []
            v=json.loads(sp.check_output([BIN/"nativeC","reference",HERE/"probe.vive","chunks_trace",*map(str,c[:-1]),*policy,"--fuel","3500000"]))
            assert v==dict(status="ok" if int(stock[0]) else "err",result=int(stock[1]) if int(stock[0]) else None)
            refs+=1
    assert next(lines,None) is None
    summary,=invoke(tmp/"native",histories,"--summary");physical,addresses=map(int,summary.split())
    assert views==physical and addresses>0
    print(len(cases),"stock Rust ranges;",len(histories),"native histories;",refs,"Reference;",negative,
          "checker refusals;",views,"returned ranges;",addresses,"original payload addresses")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve(), p.parse_args().sanitize)
