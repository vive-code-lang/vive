"""Compare typed range transfers with Rust and verify exact backing, payload and refusal histories."""
from itertools import product
from pathlib import Path
import gzip
import json
import os
import re
import subprocess as sp
import sys

here=Path(__file__).resolve().parent;core=here.parents[1];out,issuer=map(Path,sys.argv[1:]);out.mkdir()
bins=issuer/".lake/build/bin";worker=core/"bench/slice-match/query-only/Worker.lean";cc=os.environ.get("CC","clang-18")
def run(*args,data=None):
    p=sp.run(args,input=data,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-1800:]))
    return p.stdout
def tape(rows):return "".join(" ".join(map(str,r))+"\n" for r in rows)
def make(d,kind):
    s=(here/"trace.vive.in").read_text()
    words=kind=="word"
    replacements=dict(LIB=os.path.relpath(core/"std/slice_range_transfer.vive",d),T=kind,
        MAKE="set item head" if words else "xor tail head 90\n  owner.from item head tail else refused",
        READ="set head value" if words else "owner.load head value 0 else malformed",
        SAME_OR_COPY=("eq mode 1 -> sibling copy\nsibling:\n  " if words else "")+
            f"call vector_swap_disjoint_slices<{kind}> left a b c d -> accepted rejected"+
            ("\ncopy:\n  call vector_copy_within_words left a b c -> accepted rejected" if words else ""))
    for k,v in replacements.items():s=s.replace("@"+k+"@",v)
    if not words:s=s.replace("done:\n  drop vec","malformed:\n  drop value\n  drop vec\n  return err\ndone:\n  drop vec")
    p=d/"trace.vive";p.write_text(s);return p
def observe(unit,src,kind):
    specs=[("vector_swap_with_slice","open_range(a0,*a1,*a2,a3,*a4,*a5,0);","a0,a3"),
           ("vector_swap_disjoint_slices","open_range(a0,*a1,*a2,NULL,*a3,*a4,1);","a0,NULL")]
    if kind=="word":specs.append(("vector_copy_within_words","open_range(a0,*a1,*a2,NULL,*a3,0,2);","a0,NULL"))
    header='#include "observe.inc"\n'
    unit,n=re.subn(r"(?m)^(?=static inline (?:bool|int) vv_p_0\()",lambda _:header,unit,count=1);assert n==1
    symbols={}
    for name,start,arguments in specs:
        symbol=run("lean","--run",worker,src,"ranges",name).strip();symbols[name]=symbol
        original=re.search(r"^static inline (?:bool|int) "+symbol+r"\([^\n]+\) \{\n.*?^\}",unit,re.M|re.S)[0]
        assert ") {\n" in original and "return true;" in original and "return false;" in original
        marked=original.replace(") {\n",") {\n"+start+"\n",1)
        for status in ("true","false"):
            marked=marked.replace("return "+status+";",f"close_range({arguments},{status}); return {status};")
        unit=unit.replace(original,marked)
    return unit,symbols

def model(case,kind,deny):
    n,m,a,b,c,d,mode,same=case
    calls=0;left=[];right=[]
    def allocate():
        nonlocal calls
        i=calls;calls+=1;return i
    def fill(bank,count,base):
        if count and allocate()==deny:return False
        for i in range(count):
            tag=base+i;tag=(tag&3) if same else tag
            attempt=allocate() if kind=="owner" else -2
            if attempt==deny:return False
            bank.append((attempt,16,tag))
        return True
    if not fill(left,n,0) or not fill(right,m,32):
        return (0,0,calls),list(reversed(right))+list(reversed(left)) if kind=="owner" else [],(0,0,0,0)
    if mode==2:
        ok=a<=b<=n and c<=n and b-a<=n-c
        if ok:left[c:c+b-a]=left[a:b]
    else:
        target=right if mode==0 else left
        ok=a<=b<=n and c<=d<=len(target) and b-a==d-c and (mode==0 or a==b or b<=c or d<=a)
        if ok:left[a:b],target[c:d]=target[c:d],left[a:b]
    h=231+int(ok);mask=(1<<64)-1
    for _,_,tag in reversed(left):h=(33*h+tag)&mask
    h=(33*h+999)&mask
    for _,_,tag in reversed(right):h=(33*h+tag)&mask
    return (1,h,calls),list(reversed(left))+list(reversed(right)) if kind=="owner" else [],(1,int(ok),b-a if ok else 0,n+(m if mode==0 else 0))

def ranges(n):
    return {(0,0),(n,n),(0,n),(0,min(n,1)),(max(n-1,0),n),(1,max(1,n-1)),(1,0),(0,n+1)}
def all_cases():
    rows=set()
    for n,m in product((0,1,4,9),(0,3,7)):
        for mode,same in product(range(3),range(2)):
            for (a,b),(c,d) in product(ranges(n),ranges(m if mode==0 else n)):
                rows.add((n,m,a,b,c,d,mode,same))
    for n in range(1,9):
        for count in range(1,n+1):
            for a,c,mode in product(range(n-count+1),range(n-count+1),range(3)):
                rows.add((n,n,a,a+count,c,c+count,mode,1))
    return sorted(rows)

version=run(os.environ.get("RUSTC","rustc"),"--version").strip();assert version.startswith("rustc 1.88.0 ")
run(os.environ.get("RUSTC","rustc"),"--edition=2021","-O",here/"stock.rs","-o",out/"stock")
all_rows=all_cases();rust=run(out/"stock",data=tape(all_rows)).splitlines();gold=dict(zip(all_rows,rust,strict=True))
(out/"rust.tsv").write_text("\n".join(tape([c]).strip()+"\t"+line for c,line in gold.items())+"\n")
summary={}
for kind in ("word","owner"):
    d=out/kind;d.mkdir();src=make(d,kind)
    (d/"checked.stdout").write_text(run(bins/"vive","check",src))
    unit=run(bins/"nativeC","export",src,"ranges","run_ranges");(d/"unit.c").write_text(unit)
    marked,symbols=observe(unit,src,kind);(d/"observed.c").write_text(marked);(d/"symbols.json").write_text(json.dumps(symbols)+"\n")
    flags=["-std=c11","-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all","-I",issuer/"runtime","-I",d,"-I",here]
    for label in ("pristine","audit"):
        opts=(["-DAUDIT"] if label=="audit" else [])+(["-DOWNED"] if kind=="owner" else [])
        run(cc,*flags,*opts,here/"host.c","-o",d/label)
    cases=[c for c in all_rows if kind=="word" or c[6]!=2]
    raw=run(d/"pristine",data=tape([(*c,-1) for c in cases])).splitlines()
    (d/"pristine.tsv").write_text("\n".join(raw)+"\n")
    for c,line in zip(cases,raw,strict=True):
        status,_,marks=model(c,kind,-1)
        assert tuple(map(int,gold[c].split()))==(marks[1],status[1])
        assert tuple(map(int,line.split()))==status[:2]
    faults=[(7,5,1,4,c,c+3,mode,same) for c,mode,same in product((0,2,4),range(3 if kind=="word" else 2),range(2))]
    trials=[(c,-1) for c in cases]+[(c,denied) for c in faults for denied in range(model(c,kind,-1)[0][2]+1)]
    lines=run(d/"audit",data=tape([(*c,deny) for c,deny in trials])).splitlines();refs=[]
    counts=dict(native=len(raw),histories=len(trials),original_positions=0,original_releases=0,setup_denials=0,range_refusals=0)
    with gzip.open(d/"observed.tsv.gz","wt",compresslevel=2) as stream:
        for ix,((c,deny),line) in enumerate(zip(trials,lines,strict=True)):
            print(*c,deny,line,file=stream)
            flags,rest=line.split("|");ok,result,attempts,*events=rest.split()
            answer,expected,marks=model(c,kind,deny)
            assert tuple(map(int,(ok,result,attempts)))==answer and tuple(map(int,flags.split()))==marks,(kind,c,deny,line,answer,marks)
            assert [tuple(map(int,e.split(","))) for e in events]==expected,(kind,c,deny,line,expected)
            counts["original_positions"]+=marks[-1];counts["original_releases"]+=len(events)
            counts["setup_denials"]+=not answer[0];counts["range_refusals"]+=marks[0] and not marks[1]
            if ix%197==0 or deny>=0 and ix%31==0:
                args=["--deny-allocation",str(deny)] if deny>=0 else []
                rr=json.loads(run(bins/"nativeC","reference",src,"ranges",*map(str,c),*args,"--fuel","3500000"))
                assert rr==dict(status="ok" if answer[0] else "err",result=answer[1] if answer[0] else None);refs.append((c,deny,rr))
    counts["reference"]=len(refs);(d/"reference.json").write_text(json.dumps(refs)+"\n")
    summary[kind]=counts;print(kind,counts,flush=True)
(out/"qualification.json").write_text(json.dumps(dict(source=run("git","-C",core,"rev-parse","HEAD").strip(),rust_cases=len(rust),roots=summary),indent=2)+"\n")
