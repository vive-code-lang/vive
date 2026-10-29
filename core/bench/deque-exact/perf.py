"""Measure exact reserve, prior geometric growth and endpoint rotation on the same native clients."""
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0,str(core/"bench/owned-vector"))
from scoped_ir import read

cc="/usr/bin/clang-18"
flags=["-O3","-march=x86-64-v3"]
labels=["spare","contiguous-one","wrapped-one","quarter-head-half","quarter-tail-half","large-growth","cycle-ends"]
roles=["checked","geometric","previous","rust"]

def run(argv):
    p=subprocess.run(argv,text=True,capture_output=True,env=os.environ|{"LD_BIND_NOW":"1"})
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-350:],p.stderr[-1600:]))
    return p.stdout

def save(path,value):
    path.write_text(json.dumps(value,indent=2)+"\n")

def compile_rust(directory,payload,clock):
    cfg=(["--cfg","owned"] if payload=="owner" else [])+(["--cfg","clock"] if clock else [])
    obj=directory/("clock.a" if clock else "stock.a")
    run([os.environ["RUSTC"],"--edition=2021","--crate-name","exact","--crate-type=staticlib","-C","opt-level=3",
         "-C","target-cpu=x86-64-v3","-C","panic=abort",*cfg,here/"cost.rs","-o",obj])
    return obj

def compile_vive(issuer,library,directory,payload,role):
    src=directory/"trace.vive"
    fields=dict(LIB=os.path.relpath(library,directory),T=payload,
                RESERVE="deque_reserve_exact" if role=="checked" else "deque_reserve",
                MAKE="set item tag",READ="set tag item")
    if payload=="owner":
        fields.update(MAKE="xor tail tag 90\n  owner.from item tag tail else discard",
                     READ="owner.load tag item 0 else bad_item\n  owner.load tail item 1 else bad_item\n"
                          "  xor tail tail tag\n  eq tail 90 else bad_item")
    source=(here/"cost.vive.in").read_text()
    for key,value in fields.items(): source=source.replace("@"+key+"@",value)
    src.write_text(source)
    bins=issuer/".lake/build/bin"
    checked=run([bins/"vive","check",src]).strip()
    unit=run([bins/"nativeC","export",src,"bench_reserve","vive_reserve"])
    symbol=run(["lean","--run",core/"bench/slice-match/query-only/Worker.lean",src,"bench_reserve","reserve_work"]).strip()
    types=re.findall(r"static inline (bool|int) "+symbol+r"\(",unit)
    assert len(types)==2 and types[0]==types[1],(symbol,types)
    signature="static inline "+types[0]+" "+symbol+"("
    assert unit.count(signature)==2
    unit=unit.replace(signature,"__attribute__((noinline)) "+types[0]+" ring_work(").replace(symbol+"(","ring_work(")
    (directory/"unit.c").write_text(unit)
    if types[0]=="int":
        timed,hits=re.subn(r"(int status = ring_work\([^;]+\);)",r"ring_start(); \1 ring_stop();",unit)
    else:
        timed,hits=re.subn(r"if \((ring_work\([^\n]+?\))\) goto (L\d+); goto (L\d+);",
            r"{ ring_start(); bool ok = \1; ring_stop(); if (ok) goto \2; goto \3; }",unit)
    assert hits==1
    (directory/"timed.c").write_text("extern void ring_start(void), ring_stop(void);\n"+timed)
    for name,target in (("unit.c","ordinary.o"),("timed.c","timed.o")):
        run([cc,*flags,"-std=c11","-I",issuer/"runtime","-c",directory/name,"-o",directory/target])
    return checked,symbol

def position(exe):
    row,=(l.split() for l in run(["objdump","-t",exe]).splitlines() if l.split()[-1:]==["ring_work"])
    return int(row[0],16),int(row[-2],16)

def build(issuer,baseline,out,payload,previous_exact=False):
    group=out/payload
    group.mkdir(parents=True)
    rust=run([os.environ["RUSTC"],"--version"]).strip()
    assert rust.startswith("rustc 1.88.0 ")
    (group/"spacing.S").write_text('.text\n.p2align 4\n.fill 32,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
    run([cc,"-c",group/"spacing.S","-o",group/"spacing.o"])
    controls,bindings,subjects,workers,gold=[],[],{},{},{}
    for role in roles:
        directory=group/role
        directory.mkdir()
        exact=role=="checked" or (role=="previous" and previous_exact)
        policy=["-DGEOMETRIC"] if role!="rust" and not exact else []
        for name,clock in (("main",[]),("clock",["-DRING_CLOCK"])):
            run([cc,*flags,"-std=c11",*policy,*clock,"-c",here/"cost.c","-o",directory/(name+".o")])
        libs=[]
        if role=="rust":
            ordinary=compile_rust(directory,payload,False)
            timed=compile_rust(directory,payload,True)
            member,={l.split(":")[1] for l in run(["nm","-A","--defined-only",timed]).splitlines() if l.endswith(" T ring_work")}
            (directory/"cost.o").write_bytes(subprocess.check_output(["ar","p",timed,member]))
            libs=["-ldl","-lm","-lpthread"]
        else:
            source=baseline if role=="previous" else core
            workers[role]=compile_vive(issuer,source/"std/owned_deque.vive",directory,payload,"checked" if exact else role)
            ordinary,timed=directory/"ordinary.o",directory/"timed.o"
        stock=directory/"ordinary"
        run([cc,directory/"main.o",ordinary,*libs,"-o",stock])
        old_addr,old_size=position(stock)
        for n in (16,4096,65536):
            for op in range(len(labels)):
                val=int(run([stock,str(n),str(op)]))
                assert gold.setdefault(f"{n}/{op}",val)==val
                controls.append([role,"ordinary",n,op,1,val])
        places=[]
        for layout,pad in (("clock-first",[]),("clock-padded",[group/"spacing.o"])):
            exe=directory/layout
            run([cc,directory/"clock.o",*pad,timed,*libs,"-o",exe])
            addr,size=position(exe); places.append(addr%64)
            entry=dict(original=old_addr,original_bytes=old_size,address=addr,bytes=size,mod64=addr%64)
            subjects[f"{role}/{layout}"]=str(exe)
            bindings.append(dict(role=role,layout=layout,original=str(stock),object=str(timed),entries={"ring_work":entry}))
            for n in (16,65536):
                for op in range(len(labels)):
                    for reps in (1,2):
                        val,ns=map(int,run([exe,str(n),str(op),str(reps)]).split())
                        assert val==gold[f"{n}/{op}"]*reps%(1<<64) and ns>0
                        controls.append([role,layout,n,op,reps,val,ns])
        assert (places[1]-places[0])%64==32,(role,places)
    stage="exact-clock-"+payload
    save(group/"clock-config.json",dict(candidate="checked",baselines=roles[1:],layouts=["clock-first","clock-padded"],
         labels=labels,stage=stage,samples=stage+"-samples",seed=92718,
         region="One exact/geometric reserve or a bounded pop-front/push-back loop on a prepared ring. All elements and capacity are checked after the clock."))
    for name,data in (("bindings",bindings),("controls",controls),("subjects",subjects),("gold",gold),
                      ("digests",{str(op):gold[f"65536/{op}"] for op in range(len(labels))})):
        save(group/(name+".json"),data)
    save(group/"source.json",dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),
         issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),baseline=run(["git","-C",baseline,"rev-parse","HEAD"]).strip(),
         previous_policy="exact" if previous_exact else "geometric",workers=workers,rust=rust,
         compiler=run([cc,"--version"]).splitlines()[0]))
    print(payload,len(controls),"ordinary and clock controls",flush=True)

def count(group,out):
    out.mkdir()
    gold=json.loads((group/"gold.json").read_text())
    rows=[]; profiles=[]
    for n in (4096,65536):
        for op,operation in enumerate(labels):
            for role in roles:
                base=f"{role}-{n}-{operation}"
                row=dict(n=n,operation=operation,role=role)
                for scope,symbol in (("whole","vive_reserve"),("region","ring_work")):
                    f=out/(base+"-"+scope+".callgrind")
                    digest=run(["valgrind","--tool=callgrind","--quiet","--collect-atstart=no","--toggle-collect="+symbol,
                               "--callgrind-out-file="+str(f),group/role/"ordinary",str(n),str(op)])
                    assert int(digest)==gold[f"{n}/{op}"]
                    pid,total,edges=read(f,["ring_work"] if scope=="whole" else [])
                    if scope=="whole": edge=edges["ring_work"]
                    else: assert total==edge,(f,total,edge)
                    row[scope]=total; profiles.append([pid,base,scope,total])
                rows.append(row)
        with (out/"paired.tsv").open("w") as stream:
            writer=csv.DictWriter(stream,rows[0],delimiter="\t",lineterminator="\n")
            writer.writeheader();writer.writerows(rows)
    save(out/"profiles.json",profiles)

if __name__=="__main__":
    if sys.argv[1]=="build": build(*map(Path,sys.argv[2:5]),sys.argv[5],sys.argv[6:]==["--previous-exact"])
    elif sys.argv[1]=="count": count(*map(Path,sys.argv[2:]))
    else: raise SystemExit("use build ISSUER BASELINE OUT PAYLOAD or count GROUP OUT")
