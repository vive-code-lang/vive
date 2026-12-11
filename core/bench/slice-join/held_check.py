"""Replay real Rust Clone and panic traces, including native allocation identities and refusal."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_history, word_view
from core.tests.integration.reference_cases import Call

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer/".lake/build/bin"
unlimited = (1 << 64) - 1

def run(argv,tape=None):
    result=subprocess.run(argv,input=tape,capture_output=True,text=True)
    if result.returncode:
        raise RuntimeError((list(map(str,argv)),result.returncode,result.stderr[-2500:]))
    return result.stdout

def encode(cases):
    return "".join(" ".join(map(str,c))+"\n" for c in cases)

def client():
    workers=[]
    for op, scan, roots, origin in (("concat","SliceConcat","rows","@rows"),
                                    ("join","SliceJoin","rows sep","@rows&sep")):
        text=(here/"clones.vive.in").read_text()
        names={"WORKER":"clone_"+op,"SCAN":scan,"SLOT":scan+"Slot","ROOTS":roots,"ORIGIN":origin,
               "OPEN":"slice_"+op,**{k:"slice_"+op+"_"+v for k,v in
                 (("NEXT","next"),("PUT","put"),("RETRY","retry"),("FINISH","finish"),("PARTIAL","into_partial"))}}
        for key,value in names.items(): text=text.replace("@"+key+"@",value)
        workers.append(text)
    text=(here/"held.vive.in").read_text()
    files={"LIBRARY":here.parents[1]/"std/slice_join.vive",
           "DUTY":here.parent/"slice-clone/duty.vive","ITER":here.parents[1]/"std/vector_into_iter.vive"}
    for key,path in files.items(): text=text.replace("@"+key+"@",os.path.relpath(path,out))
    src=out/"held.vive"
    src.write_text(text.replace("@WORKERS@","\n".join(workers)))
    return src

src=client()
checked=run([bins/"vive","check",src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC","export",src,"held_trace","vive_held"]))
rust=run([os.environ["RUSTC"],"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([os.environ["RUSTC"],"--edition=2021","-O",here/"held.rs","-o",out/"stock"])
for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,here/"held.c","-o",out/name])

def replay(name,cases):
    text=encode(cases)
    measured=run([out/"release"],text)
    assert measured==run([out/"sanitized"],text)
    (out/(name+".tsv")).write_text(measured)
    rows=[]
    for line in measured.splitlines():
        values,events=line.split("|")
        fields=list(map(int,values.split()))
        released=[tuple(map(int,pair.split(":"))) for pair in events.split()]
        assert len({attempt for attempt,_ in released})==len(released)
        rows.append((fields[0],fields[1:],released))
    return rows

def original(case):
    _,shape,n,_,_,gap,_=case
    rows=[(i+1)*256+j+1 for i in range(n) for j in range((shape>>(2*i)) & 3)]
    sep=[16384+i+1 for i in range(gap+2)]
    return rows,sep

def verify_owners(case,copies,events):
    rows,sep=original(case)
    by_attempt=sorted(events)
    source_len=len(rows)+len(sep)
    assert [v for _,v in by_attempt]==rows+sep+copies,(case,by_attempt)
    source=dict((tag,i) for i,tag in by_attempt[:source_len])
    expected=by_attempt[source_len:]+[(source[tag],tag) for tag in sep+rows]
    assert events==expected,(case,events,expected)

cases=[]
for n in range(4):
    shapes=(0,) if n==0 else (0,3,6,12,27,37,48,63)
    for mode,shape,start,count,gap,fail in product(range(2),shapes,range(n+2),range(n+2),(0,1,2),(0,1,3,unlimited)):
        cases.append((mode,shape,n,start,count,gap,fail))
stock=run([out/"stock"],encode(cases))
(out/"stock.tsv").write_text(stock)
def sample(inputs, expected, deny=-1):
    dst, image = word_view(expected[2:], 24)
    result = expected[1] if expected[0] else None
    call = Call("held_trace", (dst, *inputs), result, after=image, fuel=1_000_000, deny=deny)
    return (*inputs, deny + 1, *expected), call

refs=[]; denied=[]; original_releases=cloned=panics=invalid=0
for i,(c,oracle,row) in enumerate(zip(cases,stock.splitlines(),replay("native",[(*c,-1) for c in cases]),strict=True)):
    attempts,measured,events=row
    expected=list(map(int,oracle.split()))
    assert measured==expected,(c,measured,expected)
    copies=expected[2:] if expected[0] else []
    verify_owners(c,copies,events)
    invalid+=not expected[0]
    panics+=bool(expected[0] and (expected[1]&7)==2)
    original_releases+=len(events)-len(copies)
    cloned+=len(copies)
    if i%277==0 or c==(1,27,3,0,3,2,3):
        refs.append(sample(c, expected))
    if c[-1]==unlimited and (i%157==0 or c in ((1,27,3,0,3,2,unlimited),(0,27,3,0,3,0,unlimited))):
        denied.extend(((*c,which),copies) for which in range(attempts))
denied_partial=0
for i,((inputs,full),row) in enumerate(zip(denied,replay("denied",[x for x,_ in denied]),strict=True)):
    attempts,measured,events=row
    assert attempts==inputs[-1]+1,(inputs,attempts)
    if measured[0]:
        code=measured[1]; prefix=measured[2:]
        assert code & 7 == 3 and prefix==full[:len(prefix)]
        verify_owners(inputs[:-1],prefix,events)
        denied_partial+=1
    else:
        rows,sep=original(inputs[:-1])
        got=[v for _,v in sorted(events)]
        assert got==(rows+sep)[:len(got)]
    if i%21==0 or measured[0] and i%9==0:
        refs.append(sample(inputs[:-1], measured, inputs[-1]))
count = check_history(issuer, src, out, refs)
reference = f"{count} Reference histories with original and cloned owners settled"
summary=dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
             checked=checked,rust=rust,cases=len(cases),invalid=invalid,caught_clone_panics=panics,original_releases=original_releases,
             clone_releases=cloned,denials=len(denied),denied_with_partial=denied_partial,reference=reference)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+'\n')
print(summary)
