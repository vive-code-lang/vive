from pathlib import Path
from importlib import import_module
import csv,itertools,json,math,os,random,subprocess,sys,time
root=Path("/tmp/xatu-immediate-only")
old=Path("/tmp/xatu-compact-tuned")
core=root/"core"
sys.path.insert(0,str(core))
oracle=import_module("bench.compact-finish.measure").digest
kinds=("finish_words","finish_owners","dedup_words","dedup_owners")
arms=("candidate","parent","rust","cpp")
def call(record,cmd,**context):
    cmd=list(map(str,cmd));start=time.time_ns()
    proc=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    out,err=proc.communicate();end=time.time_ns()
    print(json.dumps(dict(**context,argv=cmd,pid=proc.pid,start_ns=start,end_ns=end,status=proc.returncode,stdout=out,stderr=err)),file=record,flush=True)
    if proc.returncode: raise RuntimeError((cmd,proc.returncode,err))
    return out,err
def build():
    log=(root/"release-build.jsonl").open("x")
    products=root/"products";products.mkdir()
    checks=audits=0
    for k in kinds:
        src=core/"bench"/("compact-finish" if k.startswith("finish") else "vector-dedup")/f"{k}.vive"
        frozen=old/"timing"/k;d=products/k;d.mkdir()
        c,err=call(log,[core/".lake/build/bin/nativeC","export",src,k+"_run","vive_"+k])
        assert not err
        (d/"candidate.c").write_text(c)
        baseline=(frozen/f"{k}.c").read_text()
        manual=(Path("/tmp/xatu-compact-guards/immediate")/f"{k}.c").read_text()
        print(k,"manual equal",manual==c,"guard sites",baseline.count(".kept <"),c.count(".kept <"),flush=True)
        obj=d/"candidate.o"
        call(log,["/usr/bin/clang","-O3","-march=x86-64-v3","-std=c11","-DVIVE_OBSERVE=0","-I",core/"runtime","-c",d/"candidate.c","-o",obj])
        for suffix in ("","-audit"):
            extra=[frozen/"audit.o"] if suffix else []
            call(log,["/usr/bin/clang",frozen/f"{k}-vive{suffix}-clock.o",*extra,obj,"-pthread","-lm","-ldl","-o",d/("candidate"+suffix)])
            for a in arms[1:]: (d/(a+suffix)).symlink_to(frozen/(k+"-"+("vive" if a=="parent" else a)+suffix))
        original={ (int(r["n"]),int(r["mode"]),r["app"]):r for r in csv.DictReader((frozen/"allocations.tsv").open(),delimiter="\t")}
        for n,m in itertools.product((0,1,2,9,16,32,4096,65536),range(4)):
            for a in arms:
                h=oracle(k,n,m)
                out,err=call(log,[d/a,n,m,1]); assert not err and int(out.split()[0])==h; checks+=1
                if n>=4096:
                    out,err=call(log,[d/(a+"-audit"),n,m,1])
                    rr=original[n,m,("vive" if a in ("candidate","parent") else a)]
                    assert int(out.split()[0])==h and list(map(int,err.split()))==[int(rr[f]) for f in ("malloc","calloc","initial_realloc","frees","resizes","size16")]
                    audits+=1
    print(checks,"digests;",audits,"exact allocator components",flush=True)
def timed():
    os.sched_setaffinity(0,{30})
    log=(root/"qualified-dispatch.jsonl").open("x")
    def invoke(k,n,m,a,count,block,pos,phase):
        out,err=call(log,[root/"products"/k/a,n,m,count],case=k,n=n,mode=m,arm=a,repeats=count,block=block,position=pos,phase=phase)
        h=oracle(k,n,m); digest,elapsed=map(int,out.split()); assert not err and digest==h*count%(1<<64)
        return elapsed,h
    options=tuple(itertools.permutations(arms));rng=random.Random(20261026)
    cells=list(itertools.product(kinds,(4096,65536),range(4)));rps={};orders={}
    for k,n,m in cells:
        # Use pilots of at least 30ms before choosing the within-cell common count.
        initial=min(invoke(k,n,m,a,4,-1,-1,"pilot")[0]/4 for a in arms)
        cal=max(4,math.ceil(30_000_000/initial))
        per=min(invoke(k,n,m,a,cal,-1,-1,"calibrate")[0]/cal for a in arms)
        rps[k,n,m]=math.ceil(160_000_000/min(initial,per))
        seq=list(options);rng.shuffle(seq);orders[k,n,m]=seq
    (root/"qualified-reps.json").write_text(json.dumps({f"{k}-{n}-{m}":v for (k,n,m),v in rps.items()},indent=2)+"\n")
    with (root/"qualified-timings.tsv").open("x",buffering=1) as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(("block","case","n","mode","position","arm","cpu","repeats","elapsed_ns","digest"))
        for b in range(24):
            rng.shuffle(cells)
            for cell in cells:
                for pos,a in enumerate(orders[cell][b]):
                    elapsed,h=invoke(*cell,a,rps[cell],b,pos,"timed")
                    w.writerow((b,*cell,pos,a,30,rps[cell],elapsed,h))
            print(f"block {b+1}/24 done",flush=True)
if __name__=="__main__": (timed if "--time" in sys.argv else build)()
