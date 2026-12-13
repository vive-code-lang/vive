"""Check copied words, deep clone identity, partial recovery and every exercised allocator refusal."""
from itertools import product
from pathlib import Path
import gzip
import json
import os
import re
import subprocess as sp
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
out,issuer=map(Path,sys.argv[1:]);out.mkdir()
bins=issuer/".lake/build/bin"
sys.path.insert(0, str(core.parent))
from core.bench.host_oracle import worker_declaration, worker_symbols
from core.tests.integration.reference_cases import Call, check_calls
cc=os.environ.get("CC","clang-18");rust=os.environ.get("RUSTC","rustc")
mask=(1<<64)-1


def run(*args,data=None):
    p=sp.run(args,input=data,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-2200:]))
    return p.stdout


def tape(rows):
    return "".join(" ".join(map(str,x))+"\n" for x in rows)


def digest(tags):
    h=len(tags)
    for x in reversed(tags):h=(33*h+x)&mask
    return h


def mark(unit,src):
    names=("slice_to_vec","vector_extend_from_slice","slice_clone_next","slice_clone_put","slice_clone_cancel","slice_clone_finish","slice_clone_into_partial")
    symbols=worker_symbols(issuer,src,"owners",(*names,"owners"))
    def body(name):
        signature,_,_=worker_declaration(unit,symbols[name])
        return re.search(r"^"+re.escape(signature)+r" \{\n.*?^\}",unit,re.M|re.S)[0]
    scan=re.search(r"(vv_type_\d+) \*restrict a1",body("slice_to_vec"))[1]
    slot=re.search(r"(vv_type_\d+) \*restrict a2",body("slice_clone_next"))[1]
    header=f'typedef {scan} Scan;\ntypedef {slot} Slot;\n#include "observe.inc"\n'
    entry,_,_=worker_declaration(unit,symbols.pop("owners"))
    unit=unit.replace(entry+";",header+entry+";",1)
    hooks=("begin_clone(a0,a1);","begin_clone(&a0,a2);","next_original(&a0,a2,*a3);","put_clone(&a0,a2,a3);",
           "cancel_clone(a2);","finish_clone(&a0,a2);","finish_clone(&a0,a2);")
    for name,hook in zip(names,hooks,strict=True):
        old=body(name);assert old.count("return true;")==1
        unit=unit.replace(old,old.replace("return true;",hook+" return true;"))
    return unit,symbols


def build(kind):
    d=out/kind;d.mkdir();src=here/(kind+".vive")
    (d/"checked.stdout").write_text(run(bins/"vive","check",src))
    unit=run(bins/"nativeC","export",src,kind,"vive_"+kind);(d/"unit.c").write_text(unit)
    if kind=="owners":
        observed,symbols=mark(unit,src);(d/"observed.c").write_text(observed);(d/"symbols.json").write_text(json.dumps(symbols)+"\n")
    flags=["-std=c11","-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all","-I",issuer/"runtime","-I",d,"-I",here]
    for label in ("pristine","audit"):
        opts=["-DWORDS"] if kind=="words" else []
        if label=="audit":
            opts.append("-DAUDIT")
            if kind=="owners":opts.append("-DOBSERVE_CLONES")
        run(cc,*flags,*opts,here/"host.c","-o",d/label)
    return d,src


def word_model(c,deny):
    n,first,stop,copies,one=c;calls=int(n>0)
    if n and deny==0:return (0,0,1)
    if not first<=stop<=n:return (0,0,calls)
    if one:copies=1
    width=stop-first
    if width*copies>mask:return (0,0,calls)
    if width*copies:
        if deny==calls:return (0,0,calls+1)
        calls+=1
    tags=[] if not width else list(range(first+7,stop+7))*copies
    return (1,digest(tags),calls)


def owner_model(c,deny):
    n,first,stop,extend,prefix,limit,retry=c
    calls=0;original=[];previous=[];clones=[]
    def allocate(tag=None,group=None):
        nonlocal calls
        number=calls;calls+=1
        if deny==number:return False
        if group is not None:group.append((number,16,tag))
        return True
    empty=(0,0,0,0,0)
    def refused():
        return (0,0,calls),list(reversed(previous))+list(reversed(original)),empty,(0,0)
    if n and not allocate():return refused()
    for tag in range(n):
        if not allocate(tag,original):return refused()
    if not first<=stop<=n:return refused()
    width=stop-first
    if extend:
        if prefix and not allocate():return refused()
        for tag in range(64,64+prefix):
            if not allocate(tag,previous):return refused()
    if width and not allocate():return refused()
    wanted=min(width,limit);tried=0
    for tag in range(first,first+wanted):
        tried+=1
        if not allocate(tag,clones):break
    size=len(previous)+len(clones)
    h=digest([e[2] for e in previous+clones])
    marks=(1,tried*(1+retry),len(clones),tried*retry+int(len(clones)<tried),1)
    events=list(reversed(original))+list(reversed(clones))+list(reversed(previous))
    return (1,h,calls),events,marks,(size,len(clones))


def reference(directory,src,samples,extra=()):
    calls=[Call(src.stem,args+extra,value if ok else None,deny=deny,fuel=3_000_000)
           for args,deny,(ok,value,_) in samples]
    checked=check_calls(src,calls,issuer)
    rows=[(args,deny,row) for (args,deny,_),row in zip(samples,checked,strict=True)]
    (directory/"reference.json").write_text(json.dumps(rows)+"\n")


version=run(rust,"--version").strip();assert version.startswith("rustc 1.88.0 ")
run(rust,"--edition=2021","-O",here/"stock.rs","-o",out/"stock")
w,src=build("words")
word_cases=sorted({(n,a,b,c,one) for n in (0,1,4,9,17) for a,b in {(0,n),(0,0),(n,n),(1,max(n-1,1)),(1,0),(0,n+1)}
                   for c,one in product((0,1,2,3,8),range(2))}|{(4,1,3,mask,0),(4,4,4,mask,0),(4,0,4,mask,1)})
gold=run(out/"stock",data=tape([(0,*c) for c in word_cases])).splitlines()
(w/"rust.tsv").write_text("\n".join(gold)+"\n")
wtrials=[(c,d) for c in word_cases for d in (-1,*range(word_model(c,-1)[2]+1))]
wraw=run(w/"audit",data=tape([(*c,d) for c,d in wtrials])).splitlines()
(w/"observed.tsv").write_text("\n".join(tape([(*c,d)]).strip()+"\t"+line for (c,d),line in zip(wtrials,wraw,strict=True))+"\n")
pristine=run(w/"pristine",data=tape([(*c,-1) for c in word_cases])).splitlines();(w/"pristine.tsv").write_text("\n".join(pristine)+"\n")
for c,line,native in zip(word_cases,gold,pristine,strict=True):
    assert tuple(map(int,line.split()))==tuple(map(int,native.split()))==word_model(c,-1)[:2]
refs=[];denials=0
for i,((c,d),line) in enumerate(zip(wtrials,wraw,strict=True)):
    expected=word_model(c,d);assert tuple(map(int,line.split()))==expected,(c,d,line,expected)
    denials+=d>=0 and word_model(c,-1)[0] and not expected[0]
    if i%47==0 or c[3]==mask and d==-1:refs.append((c,d,expected))
reference(w,src,refs)
word_summary=dict(rust=len(gold),native_histories=len(wraw),allocation_refusals=denials,reference=len(refs))
print("words",word_summary,flush=True)

d,src=build("owners")
cases=sorted({(n,a,b,extend,prefix,limit,retry) for n in (0,1,4,9,17) for a,b in {(0,n),(0,0),(n,n),(1,max(n-1,1)),(1,0),(0,n+1)}
              for extend,prefix,limit,retry in product(range(2),(0,3),(0,1,3,n+1),range(2)) if extend or prefix==0})
rust_cases=[(c,fail) for c in cases for fail in (mask,0,2)]
rgold=run(out/"stock",data=tape([(1,*c[:6],fail) for c,fail in rust_cases])).splitlines()
(d/"rust.tsv").write_text("\n".join(tape([(*c,fail)]).strip()+"\t"+line for (c,fail),line in zip(rust_cases,rgold,strict=True))+"\n")
panics=0
for (c,fail),line in zip(rust_cases,rgold,strict=True):
    n,first,stop,extend,prefix,limit,_=c;ok,full,h,size,copies,drops=map(int,line.split())
    if not first<=stop<=n:assert (ok,full,h,size,copies,drops)==(0,0,0,0,0,0);continue
    wanted=min(stop-first,limit);done=min(wanted,fail);expected_full=int(done==wanted)
    tags=(list(range(64,64+prefix)) if extend else [])+list(range(first,first+done))
    if not expected_full and not extend:tags=[]
    assert (ok,full,h,size,copies,drops)==(1,expected_full,digest(tags),len(tags),done,done if not extend and not expected_full else 0)
    panics+=1-expected_full
native=run(d/"pristine",data=tape([(*c,report,-1) for c in cases for report in range(3)])).splitlines()
(d/"pristine.tsv").write_text("\n".join(native)+"\n")
for i,c in enumerate(cases):
    status,_,_,sizes=owner_model(c,-1)
    assert [tuple(map(int,v.split())) for v in native[i*3:i*3+3]]==[(status[0],x) for x in (status[1],*sizes)]
fault_cases=[(9,1,8,e,p,limit,retry) for e,p,limit,retry in product(range(2),(0,3),(1,9),range(2)) if e or p==0]
fault_cases += [(0,0,0,1,3,3,1),(4,2,1,1,3,2,1)]
trials=[(c,-1) for c in cases]+[(c,j) for c in fault_cases for j in range(owner_model(c,-1)[0][2]+1)]
lines=run(d/"audit",data=tape([(*c,0,deny) for c,deny in trials])).splitlines()
refs=[];counts=dict(checked_borrows=0,independent_clones=0,cancellations=0,original_releases=0,setup_refusals=0,clone_refusals=0)
with gzip.open(d/"observed.tsv.gz","wt",compresslevel=2) as f:
    for i,((c,deny),line) in enumerate(zip(trials,lines,strict=True)):
        print(*c,0,deny,line,file=f)
        marks,history=line.split("|");ok,h,attempts,*events=history.split()
        want,event_list,marked,_=owner_model(c,deny)
        assert tuple(map(int,marks.split()))==marked and (int(ok),int(h),int(attempts))==want,(c,deny,line,want,marked)
        assert [tuple(map(int,e.split(","))) for e in events]==event_list,(c,deny,line,event_list)
        counts["checked_borrows"]+=marked[1];counts["independent_clones"]+=marked[2];counts["cancellations"]+=marked[3]
        counts["original_releases"]+=len(events)
        if deny>=0 and not want[0] and owner_model(c,-1)[0][0]:counts["setup_refusals"]+=1
        if deny>=0 and marked[0] and marked[2]<owner_model(c,-1)[2][2]:counts["clone_refusals"]+=1
        if i%63==0 or deny>=0 and i%17==0:refs.append((c,deny,want))
reference(d,src,refs,(0,))
owners_summary=dict(rust=len(rgold),rust_clone_panics=panics,native_reports=len(native),native_histories=len(trials),reference=len(refs),**counts)
print("owners",owners_summary,flush=True)
(out/"qualification.json").write_text(json.dumps(dict(source=run("git","-C",core,"rev-parse","HEAD").strip(),issuer=run("git","-C",issuer,"rev-parse","HEAD").strip(),rust=version,words=word_summary,owners=owners_summary),indent=2)+"\n")
