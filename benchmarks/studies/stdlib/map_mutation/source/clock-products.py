"""Bracket only the previously profiled edit_keys/edit_values calls, using fresh maps for each observation."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

core, issuer, first, chosen, out = map(Path, sys.argv[1:6])
kind = sys.argv[6]
out.mkdir()
here = Path(__file__).resolve().parent
bench = core / "bench/map-mut"
cc, cxx = "/usr/bin/clang-18", "/usr/bin/clang++-18"
flags = ["-O3", "-march=x86-64-v3"]
rustc = os.environ["RUSTC"]

def run(args):
    p = subprocess.run(args, capture_output=True, text=True, env=os.environ|{"LD_BIND_NOW":"1"})
    if p.returncode:
        raise RuntimeError((list(map(str,args)),p.returncode,p.stdout[-400:],p.stderr[-1400:]))
    return p.stdout

def once(source, before, after):
    assert source.count(before) == 1, before
    return source.replace(before,after)

def symbol(path,name):
    row, = (l.split() for l in run(["objdump","-t",path]).splitlines() if l.split()[-1:] == [name])
    return int(row[0],16),int(row[-2],16)

host = (bench / "cost.c").read_text()
start = host.index("int main(")
end = host.index("    size_t limit=",start)
host = host[:start]+"static uint64_t one_table(size_t n,size_t mode,size_t policy,size_t sparse){\n"+host[end:]
host = once(host,'printf("%"PRIu64"\\n",(seen*33+n)*33+change);','uint64_t digest=(seen*33+n)*33+change;')
host = once(host,"free(visited);free(image);","free(visited);free(image);return digest;")
(out / "checked-client.inc").write_text(host)
run([cc,*flags,"-std=c11","-I",out,"-c",here/"clock.c","-o",out/"clock.o"])
(out/"spacing.S").write_text(".text\n.p2align 4\n.fill 32,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
run([cc,"-c",out/"spacing.S","-o",out/"spacing.o"])
labels = ["keys-dense-edit","values-dense-edit","keys-sparse-edit","values-sparse-edit"]
if kind == "owner":
    labels += ["keys-dense-replace","values-dense-replace"]
subjects, bindings, controls, digests = {}, [], [], {}
for role,history in [("checked",chosen),("original",first),("rust",first),("cpp",first)]:
    d=out/role
    d.mkdir()
    original=history/kind/("vive" if role in ("original","checked") else role)
    compiler,libs=cc,[]
    if role in ("original","checked"):
        unit=(history/kind/"unit.c").read_text()
        unit="extern void map_clock_start(void), map_clock_stop(void);\n"+unit
        for name in ("edit_keys","edit_values"):
            pat=rf"if \(({name}\([^\n]+?\))\) goto (L\d+); goto (L\d+);"
            unit,n=re.subn(pat,r"{map_clock_start();bool visited=\1;map_clock_stop();if(visited)goto \2;goto \3;}",unit)
            assert n==1,(name,n)
        (d/"timed.c").write_text(unit)
        obj=d/"timed.o"
        runtime = Path(os.environ["VIVE_MAP_FIRST_RUNTIME"]) if role == "original" and "VIVE_MAP_FIRST_RUNTIME" in os.environ else issuer / "runtime"
        run([cc,*flags,"-std=c11","-I",runtime,"-c",d/"timed.c","-o",obj])
    elif role=="cpp":
        compiler=cxx
        unit='extern "C" void map_clock_start(),map_clock_stop();\n'+(bench/"cost.cpp").read_text()
        unit=once(unit,"    bool ok=mode ?","    map_clock_start();\n    bool ok=mode ?")
        unit=once(unit,"    if(!ok)return false;","    map_clock_stop();\n    if(!ok)return false;")
        (d/"timed.cpp").write_text(unit)
        obj=d/"timed.o"
        run([cxx,*flags,"-std=c++20","-stdlib=libstdc++","-I",bench,*(["-DOWNED"] if kind=="owner" else []),
             "-c",d/"timed.cpp","-o",obj])
    else:
        unit='extern "C" {fn map_clock_start(); fn map_clock_stop();}\n'+(bench/"cost.rs").read_text()
        unit=once(unit,"    let seen=if mode==0","    map_clock_start();\n    let seen=if mode==0")
        unit=once(unit,"    let Some(seen)=seen else","    map_clock_stop();\n    let Some(seen)=seen else")
        (d/"cost.rs").write_text(unit)
        obj=d/"stock.a"
        run([rustc,"--edition=2021","--crate-type=staticlib","-C","opt-level=3","-C","target-cpu=x86-64-v3",
             "-C","panic=abort",*(["--cfg","owned_items"] if kind=="owner" else []),d/"cost.rs","-o",obj])
        libs=["-ldl","-lm","-lpthread"]
    for layout,pad in [("clock-first",[]),("clock-padded",[out/"spacing.o"])]:
        exe=d/layout
        run([compiler,out/"clock.o",*pad,obj,*libs,"-o",exe])
        subjects[role+"/"+layout]=str(exe)
        entries={}
        for name in ("edit_keys","edit_values"):
            old,old_size=symbol(original,name)
            pos,size=symbol(exe,name)
            entries[name]=dict(original=old,original_bytes=old_size,address=pos,bytes=size,mod64=pos%64)
        bindings.append(dict(role=role,layout=layout,original=str(original),object=str(obj),entries=entries))
        for n in (16,65536):
            for mode in range(len(labels)):
                args=[str(n),str(mode%2),str(2 if mode>=4 else 1),str(int(mode in (2,3)))]
                expect=int(run([original,*args]))
                if n==65536:
                    assert digests.setdefault(str(mode),expect)==expect
                for reps in (1,2):
                    digest,ns=map(int,run([exe,str(n),str(mode),str(reps)]).split())
                    assert digest==expect*reps and ns>0
                    controls.append([role,layout,n,mode,reps,digest,ns])
    for name in ("edit_keys","edit_values"):
        mods=[b["entries"][name]["mod64"] for b in bindings if b["role"]==role]
        assert (mods[1]-mods[0])%64==32,(role,name,mods)

config=dict(candidate="checked",baselines=["original","rust","cpp"],layouts=["clock-first","clock-padded"],
            labels=labels,samples="map-"+kind+"-samples",stage="fresh-map-"+kind,seed=27659,
            region="One full edit_keys or edit_values on a fresh map. Table construction, final drain, and key/payload verification are outside the timed interval.")
for name,data in [("subjects",subjects),("bindings",bindings),("controls",controls),("digests",digests),("clock-config",config)]:
    (out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
print(kind,len(subjects),len(bindings)*2,len(controls))
