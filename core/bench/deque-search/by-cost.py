"""Count a batch of actual comparator searches separately from ring construction and teardown."""
from itertools import product
from pathlib import Path
import csv
import json
import os
import subprocess
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
sys.path.insert(0,str(core/"bench/owned-vector"))
from scoped_ir import read
def run(args):
    p=subprocess.run(args,capture_output=True,text=True,env=os.environ|{"LD_BIND_NOW":"1"})
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stdout[-300:],p.stderr[-1500:]))
    return p.stdout
cc,cxx="/usr/bin/clang-18","/usr/bin/clang++-18"
flags=["-O3","-march=x86-64-v3"]
rustc=os.environ["RUSTC"]
rust=run([rustc,"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([cc,*flags,"-std=c11","-c",here/"by-cost.c","-o",out/"main.o"])
rows,profiles,controls=[],[],[]
for kind in ("word","owner"):
    folder=out/kind
    folder.mkdir()
    src=folder/"queries.vive"
    source=(here/"by-cost.vive.in").read_text()
    make="set item key" if kind=="word" else "xor tail key 90\n  owner.from item key tail else refused"
    get="ref.word key item" if kind=="word" else "ref.load key item 0 else bad_item"
    cleanup="" if kind=="word" else "bad_item:\n  drop item"
    for a,b in {"@LIB@":os.path.relpath(core/"std/deque_search.vive",folder),"@T@":kind,
                "@MAKE@":make,"@READ@":get,"@READ_FAILURE@":cleanup}.items():
        source=source.replace(a,b)
    src.write_text(source)
    bins=issuer/".lake/build/bin"
    run([bins/"vive","check",src])
    unit=run([bins/"nativeC","export",src,"searching","vive_searching"])
    sym=run(["lean","--run",core/"bench/slice-match/query-only/Worker.lean",src,"searching","queries"]).strip()
    signature="static inline bool "+sym+"("
    assert unit.count(signature)==2
    unit=unit.replace(signature,"__attribute__((noinline)) bool deque_queries(").replace(sym+"(","deque_queries(")
    (folder/"unit.c").write_text(unit)
    run([cc,*flags,"-std=c11","-I",issuer/"runtime",folder/"unit.c",out/"main.o","-o",folder/"vive"])
    run([cxx,*flags,"-std=c++20","-stdlib=libstdc++",*(["-DOWNED"] if kind=="owner" else []),
         here/"by-cost.cpp",out/"main.o","-o",folder/"cpp"])
    run([rustc,"--edition=2021","--crate-name","cost","--crate-type=staticlib","-C","opt-level=3",
         "-C","target-cpu=x86-64-v3","-C","panic=abort",*(["--cfg","owned"] if kind=="owner" else []),
         here/"by-cost.rs","-o",folder/"stock.a"])
    run([cc,out/"main.o",folder/"stock.a","-ldl","-lm","-lpthread","-o",folder/"rust"])
    for n in (0,7,4096,65536):
        for pivot,rounds,mode in product(sorted({0,n//4}),(64,4096),range(3)):
            args=list(map(str,(n,pivot,rounds,mode)))
            row=dict(kind=kind,n=n,pivot=pivot,rounds=rounds,method=("binary_search_by","binary_search_by_key","partition_point")[mode])
            gold=None
            for role in ("vive","rust","cpp"):
                exe=folder/role
                digest=int(run([exe,*args]))
                if gold is None:gold=digest
                assert digest==gold
                controls.append([kind,role,n,pivot,rounds,mode,digest])
                if n<4096:continue
                for scope,symbol in (("whole","vive_searching"),("search","deque_queries")):
                    path=folder/(role+"-"+"-".join(args)+"-"+scope+".callgrind")
                    assert int(run(["valgrind","--tool=callgrind","--quiet","--collect-atstart=no","--toggle-collect="+symbol,
                                    "--callgrind-out-file="+str(path),exe,*args]))==gold
                    pid,total,edges=read(path,["deque_queries"] if scope=="whole" else [])
                    if scope=="whole":edge=edges["deque_queries"]
                    else:assert total==edge
                    row[role+"_"+scope]=total
                    profiles.append([pid,kind,role,n,pivot,rounds,mode,scope,total,gold])
            if n>=4096:rows.append(row)
    print(kind,len(controls),len(profiles),flush=True)
with (out/"paired.tsv").open("w") as f:
    writer=csv.DictWriter(f,rows[0],delimiter="\t",lineterminator="\n")
    writer.writeheader();writer.writerows(rows)
for name,data in [("profiles",profiles),("controls",controls)]:
    (out/(name+".json")).write_text(json.dumps(data)+"\n")
q=dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
       rust=rust,clang=run([cxx,"--version"]).splitlines()[0],cells=len(rows),profiles=len(profiles),controls=len(controls))
(out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n");print(q)
