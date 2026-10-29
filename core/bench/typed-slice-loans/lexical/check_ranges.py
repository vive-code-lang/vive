"""Compare every output cell and original owner around native reversal block boundaries."""
import json
import os
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
core=here.parents[2]
out=Path(sys.argv[1])
out.mkdir()

def run(argv,rows=""):
    proc=subprocess.run(argv,input=rows,text=True,capture_output=True)
    if proc.returncode:
        raise RuntimeError((list(map(str,argv)),proc.stderr[-1700:]))
    return proc.stdout

template=(here/"range_frames.vive.in").read_text()
def program(kind,ty,make,read):
    return template.replace("KIND",kind).replace("TYPE",ty).replace("MAKE",make).replace("READ",read)
source=out/"ranges.vive"
source.write_text("import storage\n"+program("words","word","mul item i 5\n  add item item 7","set tag item")+"\n"+
                  program("owners","owner","and tag i 3\n  xor other tag 90\n  owner.from item tag other else bad","owner.load tag item 0 else bad_item"))
entry = """proc range_frame in kind:word n:word first:word count:word out:mutbytes written?:word ok = written err =
  eq kind 0 -> words owners
words:
  call range_words n first count out written ?
  return ok
owners:
  call range_owners n first count out written ?
  return ok
end
"""
with source.open("a") as fixture: fixture.write("\n"+entry)
(out/"unit.c").write_text(run([core/".lake/build/bin/nativeC","export",source,"range_frame","vive_range_frame"]))
binaries=[]
for cc,flags,name in [(os.environ["CC"],["-O3"],"clang"),(os.environ.get("GCC","gcc"),["-O3"],"gcc"),
                      (os.environ["CC"],["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"],"fatal")]:
    exe=out/name
    run([cc,*flags,"-std=c11","-I",core/"runtime","-I",out,here/"range_frames.c","-o",exe])
    binaries.append(exe)
rust=os.environ["RUSTC"]
version=run([rust,"--version"]).strip()
assert version.startswith("rustc 1.88.0 ")
run([rust,"-O",here/"range_frames.rs","-o",out/"stock"])
maximum=(1<<64)-1
cases=[]
for n in (0,1,2,7,8,9,15,16,17,31,32,33,63,64,65,127,129):
    starts=sorted({0,1,2,3,7,8,n//2,n,max(n-1,0),n+1,maximum})
    widths=sorted({0,1,2,7,8,9,15,16,17,31,32,33,n,max(n-1,0),n+1,maximum})
    cases.extend((kind,n,first,width) for kind in (0,1) for first in starts for width in widths)
refs=[]
owners=0
valid=0
baselines={}
with (out/"histories.tsv").open("w") as raw:
    for start in range(0,len(cases),64):
        batch=cases[start:start+64]
        inputs="".join(" ".join(map(str,row))+"\n" for row in batch)
        outputs=[run([program],inputs).splitlines() for program in binaries]
        assert outputs[0]==outputs[1]==outputs[2]
        stock=run([out/"stock"],inputs).splitlines()
        for j,(case,native,rust_row) in enumerate(zip(batch,outputs[0],stock,strict=True),start):
            frame,ids=native.split("|"); expected,order=rust_row.split("|")
            words=list(map(int,frame.split()))
            assert words==list(map(int,expected.split())),case
            kind,n,first,width=case
            ids=list(map(int,ids.split()))
            if kind and first==0 and width==0: baselines[n]=ids[::-1]
            assert ids==[baselines[n][int(i)] for i in order.split()]
            owners+=len(ids);valid+=words[0]
            print(*case,*words,"|",*ids,file=raw)
            if n<=33 and (j%113==0 or first==1 and width in (7,8,16,17) and n in (9,17,33)):
                refs.append((*case,*words))
(out/"reference.tsv").write_text("".join(" ".join(map(str,row))+"\n" for row in refs))
reference=run(["lean","--run",here/"RangeFrames.lean",source,out/"reference.tsv"]).strip()
summary=dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),histories=len(cases),admitted=valid,
             original_owner_releases=owners,reference=reference,rust=version,host_compilers=[run([c,"--version"]).splitlines()[0] for c in (os.environ["CC"],os.environ.get("GCC","gcc"))])
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary)
