import csv
import itertools
import json
import math
import os
import random
import subprocess
import time
from pathlib import Path
from build_screen import root, oracle

n = 65536
cells = list(itertools.product(oracle, range(4)))
arms = {kind: (("checked","run","target","rust") if kind.startswith("wrap") else
               ("checked","run","rust")) for kind in oracle}
rng = random.Random(20261026)
def invoke(log, phase, kind, mode, arm, count, block=-1, pos=-1):
    cmd = list(map(str, [root/"products"/kind/arm,n,mode,count]))
    start = time.time_ns()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    stdout, stderr = p.communicate()
    print(json.dumps(dict(phase=phase,case=kind,n=n,mode=mode,arm=arm,repeats=count,block=block,
                          position=pos,argv=cmd,pid=p.pid,start_ns=start,end_ns=time.time_ns(),
                          stdout=stdout,stderr=stderr,status=p.returncode)),file=log,flush=True)
    assert not stderr and p.returncode == 0
    result, elapsed = map(int,stdout.split())
    h = oracle[kind](kind,n,mode)
    assert result == (h * count) % (1 << 64) and elapsed > 0
    return elapsed, h
def main():
    os.sched_setaffinity(0,{30})
    log=(root/"screen-dispatch.jsonl").open("x")
    reps={}
    orders={}
    for kind, mode in cells:
        # Both pilots use the whole lifecycle and the same count within a cell.
        short=min(invoke(log,"pilot",kind,mode,a,4)[0]/4 for a in arms[kind])
        count=max(4,math.ceil(25_000_000/short))
        longer=min(invoke(log,"calibrate",kind,mode,a,count)[0]/count for a in arms[kind])
        reps[kind,mode]=math.ceil(180_000_000/min(short,longer))
        perms=list(itertools.permutations(arms[kind]))
        balanced=perms*(24//len(perms))
        rng.shuffle(balanced)
        orders[kind,mode]=balanced
    (root/"repeats.json").write_text(json.dumps({f"{k}:{m}":v for (k,m),v in reps.items()},indent=2)+"\n")
    with (root/"timings.tsv").open("x",buffering=1) as out:
        w=csv.writer(out,delimiter="\t",lineterminator="\n")
        w.writerow(("block","case","n","mode","position","arm","cpu","repeats","elapsed_ns","digest"))
        for block in range(24):
            rng.shuffle(cells)
            for kind,mode in cells:
                count=reps[kind,mode]
                for pos,arm in enumerate(orders[kind,mode][block]):
                    elapsed,h=invoke(log,"timed",kind,mode,arm,count,block,pos)
                    w.writerow((block,kind,n,mode,pos,arm,30,count,elapsed,h))
            print(f"completed block {block+1}/24",flush=True)
    print("1344 timings complete",flush=True)
if __name__=="__main__": main()
