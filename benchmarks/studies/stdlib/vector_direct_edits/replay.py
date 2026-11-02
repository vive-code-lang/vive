"""Compare complete checked and Rust ordered/swap vector-edit lifecycles."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MASK = (1 << 64)-1


def source_digest(kind, n, mode):
    # An independent list retains only record identity. Native clients move and destroy both owners.
    records = list(range(n))
    for step in range(min(n,64)):
        source = (step*2654435761+109)%n if mode else 0
        if kind == "ordered_edits":
            target = (step*2246822507+24690)%n if mode else n-1
            records.insert(target,records.pop(source))
        else:
            records[source],records[-1] = records[-1],records[source]
    h = 0
    for value in reversed(records):
        high = value+71
        for word in (value,value^90,value^165,high,high^90):
            h = (33*h+word)&MASK
    return h


def summarize(cases, samples, treatment):
    summary=[]
    for i, case in enumerate(cases):
        blocks={}
        for sample in samples:
            if sample["cell"]==i:
                blocks.setdefault(sample["block"],{})[sample["app"]] = sample["elapsed_ns"]/sample["repeats"]
        ratios={}
        for numerator,denominator in ((treatment,"parent"),(treatment,"rust"),("parent","rust")):
            values=sorted(b[numerator]/b[denominator] for b in blocks.values())
            q1,_,q3=statistics.quantiles(values,n=4,method="inclusive")
            result={"median":statistics.median(values),"iqr":[q1,q3],"below_one":sum(v<1 for v in values)}
            if len(values)==24:
                result["original_rank_interval"]=[values[6],values[17]]
            ratios[numerator+"/"+denominator]=result
        summary.append(dict(cell=i,case=case["case"],n=case["n"],mode=case["mode"],
                            ns_per_lifecycle={app:statistics.median(b[app] for b in blocks.values())
                                              for app in (treatment,"parent","rust")},paired=ratios))
    return summary


def expected_cases(schedule):
    cases=schedule["cases"]
    for c in cases:
        if source_digest(c["case"],c["n"],c["mode"])!=c["single_repeat_digest"]:
            raise ValueError(f"original independent lifecycle digest changed for {c}")
    return cases


def historical(schedule,cases,table):
    with table.open(newline="") as f:
        archive=list(csv.DictReader(f,delimiter="\t"))
    records=[]
    for i,c in enumerate(cases):
        for block,order in enumerate(schedule["orders"]):
            for pos,role in enumerate(order):
                a=archive[len(records)]
                shape=(a["case"],int(a["n"]),int(a["mode"]),int(a["block"]),int(a["position"]),a["app"],int(a["repeats"]))
                expected=(c["case"],c["n"],c["mode"],block,pos,role,c["repeats"])
                digest=int(a["digest"]); elapsed=int(a["elapsed_ns"])
                if shape!=expected or elapsed<=0 or digest!=(c["single_repeat_digest"]*c["repeats"])&MASK:
                    raise ValueError(f"historical timing row {len(records)+1} failed the frozen schedule or digest")
                records.append(dict(cell=i,block=block,position=pos,app=role,repeats=c["repeats"],elapsed_ns=elapsed,digest=digest))
    if len(records)!=len(archive):
        raise ValueError("unexpected additional historical timing rows")
    return records


def run_one(program,case,repeats,cpu):
    argv=[program,str(case["n"]),str(case["mode"]),str(repeats)]
    if cpu is not None:
        argv=["taskset","-c",str(cpu),*argv]
    proc=subprocess.run(argv,capture_output=True,text=True,check=True)
    digest,elapsed=map(int,proc.stdout.split())
    if digest!=(case["single_repeat_digest"]*repeats)&MASK or elapsed<=0:
        raise ValueError(f"{program} failed the full {case['n']}-record lifecycle")
    return digest,elapsed


def main(*, evidence=HERE, treatment="direct", environment="VIVE_VECTOR_DIRECT_EDITS", product_name="vector-direct-edits", description=__doc__):
    p=argparse.ArgumentParser(description=description)
    p.add_argument("--products",type=Path,default=Path(os.environ.get(environment,ROOT/".research-cache/benchmarks"/product_name)))
    p.add_argument("--full",action="store_true",help="the original 576 child lifetimes and original repeat counts")
    p.add_argument("--historical",action="store_true",help="reconcile all 576 retained M5 rows without executing products")
    p.add_argument("--seed",type=int,default=20261026)
    p.add_argument("--cpu",type=int,help="pin native children on Linux")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    schedule=json.loads((HERE/"schedule.json").read_text())
    if treatment != "direct":
        schedule["orders"] = [[treatment if arm == "direct" else arm for arm in block] for block in schedule["orders"]]
        schedule["original_utc"] = json.loads((evidence/"history.json").read_text())["original_utc"]
    cases=expected_cases(schedule)
    start=time.monotonic_ns();utc=datetime.now(timezone.utc).isoformat()
    if a.historical:
        records=historical(schedule,cases,evidence/"original-m5.tsv");admission=[]
    else:
        programs=json.loads((a.products/"clients.json").read_text())
        admission=[]
        for i,c in enumerate(cases):
            for role in (treatment,"parent","rust"):
                digest,_=run_one(programs[c["case"]][role],c,1,a.cpu)
                admission.append(dict(cell=i,app=role,digest=digest))
        order=schedule["orders"].copy()
        indices=list(range(len(cases)))
        if a.seed!=schedule["seed"]:
            rng=random.Random(a.seed);rng.shuffle(order);rng.shuffle(indices)
        records=[]
        for i in indices:
            c=cases[i];repeats=c["repeats"] if a.full else (16 if c["n"]==4096 else 2)
            for block,arms in enumerate(order if a.full else order[:2]):
                for pos,role in enumerate(arms):
                    digest,elapsed=run_one(programs[c["case"]][role],c,repeats,a.cpu)
                    records.append(dict(cell=i,block=block,position=pos,app=role,repeats=repeats,
                                        elapsed_ns=elapsed,digest=digest))
    report=dict(treatment=treatment,historical=a.historical,full=a.full or a.historical,seed=schedule["seed"] if a.historical else a.seed,
                platform="Apple M5 Max, shared unpinned" if a.historical else platform.platform(),cpu=a.cpu,
                measured_start_utc=schedule["original_utc"][0] if a.historical else utc,
                receiver_wall_ns=time.monotonic_ns()-start,
                cases=cases,admission=admission,samples=records,cells=summarize(cases,records,treatment))
    if a.output:
        a.output.parent.mkdir(parents=True,exist_ok=True)
        a.output.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(records)} {'historical' if a.historical else 'measured'} vector-edit child intervals across {len(cases)} shapes")
    for v in report["cells"]:
        ratios="  ".join(f"{pair} {stats['median']:.3f}×" for pair,stats in v["paired"].items())
        print(f"{v['case']} {v['n']} records, mode {v['mode']}  {ratios}")


if __name__ == "__main__":
    main()
