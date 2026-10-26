import csv,itertools,json,os,subprocess,sys,time
from importlib import import_module
from pathlib import Path
root=Path("/tmp/xatu-compact-guards");release=Path("/tmp/xatu-compact-tuned");core=release/"core";timing=release/"timing"
sys.path.insert(0,str(core))
oracle=import_module("bench.compact-finish.measure").digest
from bench.algorithms.measure import measure
kinds=("finish_words","finish_owners","dedup_words","dedup_owners")
arms=("vive","immediate","change","both")
def run(argv):
    av=list(map(str,argv));started=time.time_ns();p=subprocess.Popen(av,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    out,err=p.communicate()
    with (root/"build.jsonl").open("a") as f:
        print(json.dumps(dict(argv=av,pid=p.pid,start_ns=started,end_ns=time.time_ns(),status=p.returncode,stdout=out,stderr=err)),file=f)
    if p.returncode:raise ValueError((av,err))
    return out,err
def build():
    expected={(r["case"],int(r["n"]),int(r["mode"])):tuple(int(r[k]) for k in ("malloc","calloc","initial_realloc","frees","resizes","size16")) for r in csv.DictReader((timing/"allocations.tsv").open(),delimiter="\t") if r["app"]=="vive"}
    for k,a in itertools.product(kinds,arms):
        p=root/a;p.mkdir(exist_ok=True);t=(timing/k/(k+".c")).read_text()
        immediate="if (!((*a0).kept < (*a0).read)) goto L2; "
        change="if (!(s1.kept < s1.read)) goto L19; "
        last="if (!(s1.kept < s1.read)) goto L20; "
        assert t.count(immediate)==1
        assert t.count(change)==t.count(last)==int(k.startswith("dedup_"))
        if a in ("immediate","both"):t=t.replace(immediate,"")
        if a in ("change","both"):t=t.replace(change,"")
        unit=p/(k+".c");unit.write_text(t)
        for san in (False,True):
            cc="/usr/bin/gcc" if san else "/usr/bin/clang"
            flags=(["-O2","-fsanitize=address,undefined","-fno-omit-frame-pointer"] if san else ["-O3","-march=x86-64-v3"])
            obj=p/(k+("-san.o" if san else ".o"));binary=p/(k+"-sanitize") if san else root/(k+"-"+a)
            run([cc,*flags,"-std=c11","-DVIVE_OBSERVE=0","-I",core/"runtime","-c",unit,"-o",obj])
            run([cc,*flags,timing/k/(k+"-vive-clock.o"),obj,"-pthread","-lm","-ldl","-o",binary])
            for n,m in itertools.product((0,1,2,17,128,4096,65536),range(4)):
                out,err=run([binary,n,m,1]);assert not err and int(out.split()[0])==oracle(k,n,m)
            if not san:
                audit=p/(k+"-audit")
                run([cc,*flags,timing/k/(k+"-vive-audit-clock.o"),timing/k/"audit.o",obj,"-pthread","-lm","-ldl","-o",audit])
                for n,m in itertools.product((4096,65536),range(4)):
                    out,err=run([audit,n,m,1]);assert int(out.split()[0])==oracle(k,n,m) and tuple(map(int,err.split()))==expected[k,n,m]
        print(k,a,flush=True)
    print("896 ordinary/sanitized digest checks and128 exact prior allocator matches.",flush=True)
if __name__=="__main__":
    if "--time" in sys.argv:
        measure(root,30,list(itertools.product(kinds,range(4))),oracle,repeats=4,apps=arms)
    else:build()
