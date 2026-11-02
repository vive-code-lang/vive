"""Measure the real successor record and stable-sort source, layouts and original pairs."""
import argparse
import collections
import csv
import io
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time

from history import HERE, MASK, output, read, regrade, words
from products import ROOT, record, record_counter, stable, stable_functional
sys.path.insert(0,str(HERE.parent/"scoped_sort"))
from clocks import observe


def complete(study,role,program,original,mode):
    expected,digest=output(study,original,mode);case=original["config"]["case_args"][mode]
    argv=[program,*map(str,case),"1" if study=="record" else str(MASK)]
    p=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    expected_tail=1 if study=="stable" and role in ("candidate","before","after") else digest
    if p.returncode or p.stdout!=expected or int(p.stderr.split()[0])!=expected_tail:
        raise RuntimeError(("Complete image or tagged owner sequence changed",study,role,case,len(p.stdout),len(expected),p.stderr[-180:]))
    return dict(role=role,mode=mode,bytes=len(expected),digest=digest)


def stable_refusals(args, role):
    original = [(i << 8) | (((17 * i) ^ (i // 2)) % 11) for i in range(16)]
    results = []
    for kind in ("word", "held"):
        program = stable_functional(args, role, kind)
        def call(first, stop, halt, denied=-1):
            tape = f"16 2 {first} {stop} 0 {halt} 0 {denied}\n"
            line = subprocess.check_output([program], input=tape, text=True).strip()
            frame, _, retired = line.partition("|")
            fields = list(map(int, frame.split()))
            events = [tuple(map(int, token.split(":"))) for token in retired.split()]
            return fields, events

        for name, first, stop, halt, state, visits in (
            ("invalid subrange", 17, 16, MASK, 0, 0),
            ("first comparison refused", 0, 16, 0, 2, 0),
            ("comparison refused after three answers", 0, 16, 3, 2, 3),
        ):
            fields, events = call(first, stop, halt)
            values = fields[4:]
            if fields[1:4] != [1, state, visits] or sorted(values) != sorted(original):
                raise RuntimeError((role, kind, name, fields))
            if visits == 0 and values != original:
                raise RuntimeError((role, kind, name, "unanswered sort changed residents"))
            if kind == "held" and ([value for _, value in events] != list(reversed(values)) or
                                   len({attempt for attempt, _ in events}) != len(values)):
                raise RuntimeError((role, kind, name, "owner retirement changed", events))
            results.append(dict(role=role, kind=kind, refusal=name, observed_state=state,
                                visits=visits, residents=values, retired=events))

        denied = {0}
        if kind == "held":
            denied.update([min(a for a, _ in events), max(a for a, _ in events)])
        for attempt in sorted(denied):
            fields, retired = call(0, 16, MASK, attempt)
            expected = sorted((a, value) for a, value in events if a < attempt)
            if fields[1:] != [0] or sorted(retired) != expected:
                raise RuntimeError((role, kind, "allocator refusal", attempt, fields, retired))
            results.append(dict(role=role, kind=kind, refused_attempt=attempt,
                                allocation_attempts=fields[0], retired=retired))
    return results


def refusals(args, role, program):
    if role not in ("candidate", "previous", "before", "after"):
        return []
    if args.study == "stable":
        return stable_refusals(args, role)
    subprocess.run([program, "refuse"], check=True)
    return [dict(role=role, observations=["invalid first/count", "empty sort"])]


def series(args,original,modes,executables,cohort):
    cfg=original["config"];pairs=list(csv.DictReader(io.StringIO(original["paired_tsv"]),delimiter="\t"))
    blocks=args.blocks
    jobs=[(m,l,other,b)for m in modes for l in cfg["layouts"]for other in (cfg["baselines"]if cohort!="shipping"else ["rust"])for b in range(blocks)]
    random.Random(args.seed).shuffle(jobs);groups=[];index=0
    while index<len(jobs):
        mode,layout,other,block=jobs[index];label=cfg["labels"][mode];args_case=cfg["case_args"][mode]
        lookup=next(r for r in pairs if (r["operation"],r["layout"],r["other"])==(label,layout,other))
        calls=max(1,int(lookup["calls_per_child"])//args.batch_divisor)
        if cohort=="shipping":
            arms=["before","after","cpp","rust"];offset=block%4;order=arms[offset:]+arms[:offset]
            if block//4%2:order=order[::-1]
        else:
            protocol=original["protocol"]["orders"]
            order=["candidate"if role=="vive"else other for role in protocol[block%len(protocol)]]
        observations=[]
        for role in order:
            exe=executables[role][layout]
            if cohort=="recovered":exe=args.archived_products/("vive"if role=="candidate"else role)/layout
            r=observe(args,exe,args_case,calls,int(original["digests"][str(mode)]));observations.append(dict(role=role,**r))
        accepted=all(r["cpu_wall"]>=.98 and r["sibling_ticks"] in (0,None) for r in observations)
        groups.append(dict(mode=mode,label=label,layout=layout,other=other,block=block,order=order,accepted=accepted,observations=observations))
        if not accepted:jobs.append((mode,layout,other,block))
        index+=1
    sums=collections.defaultdict(list)
    for g in groups:
        if g["accepted"]:
            by={r["role"]:r["region_ns"]/r["calls"] for r in g["observations"]}
            for role,n in by.items():sums[g["label"],g["layout"],g["other"],role].append((n,n/by[g["other"]]))
    medians=[dict(label=k[0],layout=k[1],other=k[2],role=k[3],ns=statistics.median(n for n,_ in v),paired_ratio=statistics.median(q for _,q in v))for k,v in sums.items()]
    return dict(cohort=cohort,groups=groups,medians=medians)


def collect(args):
    orig=read("original-observations.json.gz")[args.study];grade=regrade(args.study,orig);os.sched_setaffinity(0,{args.cpu})
    small=("heap-256","scrambled-256")if args.study=="record"else ("word-mixed","held-mixed")
    modes=[i for i,l in enumerate(orig["config"]["labels"])if args.profile=="original"or l in small]
    roles=set()
    for cohort in args.cohorts:
        roles.update(("before","after","cpp","rust") if cohort=="shipping" else ["candidate",*orig["config"]["baselines"]])
    make=record if args.study=="record"else stable
    exes={};checks=[];refused=[]
    for role in sorted(roles):
        timed,cap=make(args,role,orig);exes[role]=timed
        checks.extend(complete(args.study,role,cap,orig,m)for m in modes)
        refused.extend(refusals(args,role,cap))
    physical = []
    if args.count_comparisons and args.study == "record":
        for role in sorted(roles):
            program = record_counter(args, role)
            for mode in modes:
                expected, digest = output("record", orig, mode)
                case = orig["config"]["case_args"][mode]
                run = subprocess.run([program, *map(str, case), "1"], capture_output=True, check=True)
                if run.stdout != expected:
                    raise RuntimeError(("Counted comparator changed the sorted records", role, mode))
                count = next(int(line.split(b"=")[1]) for line in run.stderr.splitlines()
                             if line.startswith(b"comparisons="))
                physical.append(dict(role=role, label=orig["config"]["labels"][mode],
                                     complete_bytes=len(expected), digest=digest, calls=count))
    return dict(physical_comparator_calls=physical,study=args.study,profile=args.profile,seed=args.seed,blocks=args.blocks,batch_divisor=args.batch_divisor,
                cpu=args.cpu,sibling=args.sibling,original=grade,checks=checks,refusals=refused,
                series=[series(args,orig,modes,exes,c)for c in args.cohorts])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--study",choices=("record","stable"),required=True)
    p.add_argument("--profile",choices=("bounded","original"),default="bounded");p.add_argument("--cohorts",nargs="+",choices=("historical","shipping","recovered"),default=["historical","shipping"])
    p.add_argument("--count-comparisons", action="store_true")
    p.add_argument("--archived-products",type=Path);p.add_argument("--comparator-object",type=Path)
    p.add_argument("--blocks",type=int);p.add_argument("--batch-divisor",type=int);p.add_argument("--seed",type=int,default=670981)
    p.add_argument("--cpu",type=int);p.add_argument("--sibling",type=int);p.add_argument("--cache",type=Path,default=ROOT/".research-cache/benchmarks/sort-successors");p.add_argument("--repo",type=Path,default=ROOT)
    for role in ("record","stable","before","after"):p.add_argument("--"+role+"-core",type=Path)
    p.add_argument("--cc",default="clang");p.add_argument("--cxx",default="clang++");p.add_argument("--rustc",default="rustc");p.add_argument("--lake",default="lake");p.add_argument("--out","--output",type=Path)
    a=p.parse_args()
    if a.cpu is None:a.cpu=min(os.sched_getaffinity(0))
    if a.sibling is None:
        peers=Path(f"/sys/devices/system/cpu/cpu{a.cpu}/topology/thread_siblings_list").read_text().strip().split(",");ids=[]
        for spec in peers:
            bounds=[int(x)for x in spec.split("-")];ids.extend(range(bounds[0],bounds[-1]+1))
        a.sibling=next((x for x in ids if x!=a.cpu),None)
    if a.blocks is None:a.blocks=8 if a.profile=="original"else 2
    if a.batch_divisor is None:a.batch_divisor=1 if a.profile=="original"else 8
    started=time.monotonic();result=collect(a);result["study_seconds"]=time.monotonic()-started
    text=json.dumps(result,separators=(",",":"))+"\n"
    if a.out:a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(text)
    else:print(text,end="")
