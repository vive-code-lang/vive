import csv,itertools,json,os,random,subprocess,time
from pathlib import Path
from build import root,digest,old

arms={"occupancy":("checked","checked_store","bounds_store","rust"),
      "layout":("bounds_store","bounds","payload","rust")}
seed=20261026; rng=random.Random(seed)
rust=old/"wrap_words-rust"
cases=list(itertools.product(arms,[65536],range(4)));order={}
repeats={0: 1261, 1: 1110, 2: 946, 3: 895}
output=root/"long-minimum"
log=(output/"timed-dispatch.jsonl").open("x")
def invoke(cohort,n,mode,arm,block,position):
    binary=rust if arm=="rust" else root/arm/"run"
    argv=list(map(str,[binary,n,mode,repeats[mode]]))
    start=time.time_ns();p=subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    out,err=p.communicate();end=time.time_ns()
    print(json.dumps(dict(cohort=cohort,n=n,mode=mode,arm=arm,block=block,position=position,
                          pid=p.pid,argv=argv,start_ns=start,end_ns=end,status=p.returncode,stdout=out,stderr=err)),file=log,flush=True)
    assert p.returncode==0 and not err
    observed,elapsed=map(int,out.split());h=digest("wrap_words",n,mode)
    assert observed==h*repeats[mode]%(2**64)
    return elapsed,h
os.sched_setaffinity(0,{30})
for case in cases:
    cohort,n,mode=case
    for a in arms[cohort]:invoke(*case,a,-1,-1)
    perm=list(itertools.permutations(arms[cohort]));rng.shuffle(perm);order[case]=perm
with (output/"timings.tsv").open("x",buffering=1) as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n");w.writerow(("cohort","n","mode","block","position","arm","cpu","repeats","elapsed_ns","digest"))
    for block in range(24):
        rng.shuffle(cases)
        for case in cases:
            cohort,n,mode=case
            for pos,a in enumerate(order[case][block]):
                elapsed,h=invoke(*case,a,block,pos);w.writerow((*case,block,pos,a,30,repeats[case[2]],elapsed,h))
print("768 independently verified long timings",flush=True)
