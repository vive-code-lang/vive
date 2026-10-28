"""Exercise exact slice descriptor retention, physical windows and both exhausted exits."""
import argparse
import json
import os
from itertools import product
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/".lake/build/bin"
MASK=2**64-1


def rows(exe, cases, *args):
    return sp.check_output([exe,*args],text=True,input="".join(" ".join(map(str,c))+"\n" for c in cases)).splitlines()


def refusals(tmp):
    imported="import "+os.path.relpath(CORE/"std/slice_windows.vive",tmp)+"\n"
    # Distinct source descriptors can point to the same backing and have exactly
    # the same bounds, including the empty range.
    prefix=("proc bad in vec:Vector<word> width:word ok = err =\n"
            "  locals left:slice<word> right:slice<word> it:SliceWindows<word>@left count:word\n"
            "  slice.open left vec 0 0 else empty_left\n  slice.open right vec 0 0 else empty_right\n"
            "  call slice_windows<word> left width it else empty_cursor\n")
    exits="\nempty_left:\n  fault\nempty_right:\n  fault\nempty_cursor:\n  fault\nend\n"
    cases=[
        (prefix+"  call slice_windows_len<word> right it count -> done done\ndone:\n  fault"+exits,
         "different view"),
        (prefix+"  drop left\n  fault"+exits,"live read span or reference"),
        (prefix.replace("count:word","count:word copied:SliceWindows<word>@right")+"  move it copied\n  fault"+exits,
         "different view"),
        ("record Escape range:slice<word>\nproc bad in x:Escape ok x err x\n  return ok\nend\n",
         "borrowed slice cannot be stored"),
        ("private record Direct<T> anchored slice<T> n:word\nprivate record Pair<T> paired a b a:Direct<T> b:Direct<T>\n"
         "proc bad in n:word ok = err =\n  return ok\nend\n","two distinct fields"),
    ]
    # A nested descriptor has its own slot, even when a sibling names the
    # same interior element. The error exit keeps this exact source too.
    nested=("private proc on_error in data:slice<word> width:word it?:SliceWindows<word>@data "
            "ok data width err data width it\n"
            "  call slice_windows<word> data width it -> made refused\nmade:\n  return err\n"
            "refused:\n  return ok\nend\n"
            "proc nested in vec:Vector<word> width:word ok = err =\n"
            "  locals outer:slice<word> left:slice<word> right:slice<word> "
            "it:SliceWindows<word>@left count:word\n"
            "  slice.open outer vec 0 3 else no_outer\n"
            "  slice.open left outer 1 1 else no_left\n"
            "  slice.open right outer 1 1 else no_right\n"
            "  call on_error left width it -> no_iter live\nlive:\n")
    end="  fault\n"+"".join(f"{label}:\n  fault\n" for label in ("no_outer","no_left","no_right","no_iter","bad_ok","bad_err"))+"end\n"
    for wrong in ("right","outer"):
        cases.append((nested+f"  call slice_windows_len<word> {wrong} it count -> bad_ok bad_err\n"+end,
                      "different view"))
    cases.append((nested+"  drop left\n"+end,"live read span or reference"))
    for i,(body,reason) in enumerate(cases):
        f=tmp/f"refusal{i}.vive";f.write_text(imported+body)
        got=sp.run([BIN/"vive","check",f],text=True,capture_output=True)
        assert got.returncode==1 and reason in got.stderr,(i,reason,got.stderr)
    return len(cases)


def interface():
    def query(module):
        return json.loads(sp.check_output([BIN/"declarations",CORE/"std"/module]))
    windows=query("slice_windows.vive")
    nominal=next(r for r in windows["nominals"] if r["name"]=="SliceWindows")
    assert nominal["anchor"]==nominal["anchorView"]=={"kind":"slice',"element":{"kind":"parameter","name":"T"}}
    assert not nominal["fields"] and not nominal["constructible"]
    step=next(p for p in windows["procedures"] if p["name"]=="slice_windows_next_back")
    data,position,view=step["formals"]
    assert data["ty"]==view["ty"]==nominal["anchorView"]
    assert position["loanFrom"]==view["loanFrom"]=="data"
    assert position["entry"] and position["ok"] and position["err"]
    assert not view["entry"] and view["ok"] and not view["err"]
    prior=next(r for r in query("vector_iter.vive")["nominals"] if r["name"]=="VectorIter")
    assert prior["anchorView"]=={"kind":"ref","element":prior["anchor"]}


def check(tmp,sanitize):
    interface()
    negative=refusals(tmp)
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",tmp/"stock"],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",HERE/"probe.vive","windows_trace","vive_window_trace"]))
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,"-I",tmp,"-I",CORE/"runtime",HERE/"audit.c","-o",tmp/"native"],check=True)
    cases=sorted({(n,f,l,w,bits) for n in (0,1,3,7,13) for f,l,w,bits in product(
        sorted({0,1,n//2,n,n+1,MASK}),sorted({0,1,2,n//2,n,n+1,MASK}),sorted({0,1,2,3,n,n+1,MASK}),(0,1,5,MASK))})
    valid=dict(zip(cases,rows(tmp/"stock",cases),strict=True))
    histories=[(*a,-1) for a in cases]
    for a in ((7,0,7,2,5),(13,0,13,3,MASK),(3,0,3,1,0)):
        histories.extend((*a,i) for i in range(a[0]+2))
    refs=0
    for i,(c,line) in enumerate(zip(histories,rows(tmp/"native",histories),strict=True)):
        n,f,l,w,bits,deny=c;calls=n+int(n>0);fail=0<=deny<calls
        expected=(0,0) if fail else tuple(map(int,valid[c[:-1]].split()))
        ok,h,total,*ev=line.split()
        assert (int(ok),int(h),int(total))==(*expected,deny+1 if fail else calls),(c,line,expected)
        events=sorted(tuple(map(int,v.split(","))) for v in ev)
        assert events==[(j+1,16,j) for j in range(n) if not fail or j+1<deny]
        if i%89==0 or deny>=0:
            policy=["--deny-allocation",str(deny)] if deny>=0 else []
            got=json.loads(sp.check_output([BIN/"nativeC","reference",HERE/"probe.vive","windows_trace",*map(str,c[:-1]),*policy,"--fuel","3000000"]))
            assert got==dict(status="ok" if expected[0] else "err",result=expected[1] if expected[0] else None)
            refs+=1
    summary,=rows(tmp/"native",histories,"--summary");views,addresses=map(int,summary.split())
    assert views and addresses
    print(len(cases),"Rust windows;",len(histories),"native histories;",refs,"Reference;",negative,
          "checker refusals;",views,"original windows;",addresses,"original payload addresses")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as folder:check(Path(folder),parser.parse_args().sanitize)
