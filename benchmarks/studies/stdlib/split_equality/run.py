"""Replay a measured held-key slice traversal using the original paired process clock."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
from statistics import median, quantiles
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from model import EDITION_IDS, HERE, MASK, cases, digest, histories
from products import ROOT, prepare
from benchmarks.measure import median_interval


def paired_summary(observations):
    left = [a for a,_ in observations]
    right = [b for _,b in observations]
    ratios = [a/b for a,b in observations]
    q25,_,q75=quantiles(ratios,n=4,method="inclusive")
    return dict(pairs=len(ratios),left_ns=median(left),right_ns=median(right),q25=q25,median=median(ratios),
                q75=q75,interval95=median_interval(ratios))


def regrade(edition):
    history=histories()[edition]
    children=history["children"]
    samples=defaultdict(dict)
    for key,_,_,_,calls,_,_,_,_,_,witness in children:
        tag,n,_,_=history["cases"][key]
        if witness != (digest(n,history["families"][tag]["pattern"])*calls & MASK):
            raise ValueError(f"original {edition} child changed its digest")
    for key,block,order,accepted,indexes in history["pairs"]:
        rows=[children[i] for i in indexes]
        if any(row[:4]!=[key,arm,"full",block] for row,arm in zip(rows,order,strict=True)):
            raise ValueError(f"original {edition} pair changed its child")
        if accepted != all(r[8]>=.98 and r[9]==0 for r in rows):
            raise ValueError(f"original {edition} pair changed its admission")
        if accepted:
            rates={r[1]:r[6]/r[4] for r in rows}
            samples[key][block]=(rates["vive"],rates["rust"])
    summaries=[dict(case=key,**paired_summary(list(samples[key].values()))) for key in range(len(history["cases"]))]
    # The retained table labels change by edition. Its two time columns always follow measured arm order.
    expected=Counter()
    for row in history["original_table"]:
        ns=[int(v) for k,v in row.items() if k.endswith("_ns")]
        quartiles=[float(row.get(k,row.get("paired_"+k))) for k in ("q25","median","q75")]
        expected[(int(row["n"]),row["layout"],*ns,*quartiles)]+=1
    actual=Counter()
    for item in summaries:
        _,n,_,layout=history["cases"][item["case"]]
        actual[(n,layout,round(item["left_ns"]),round(item["right_ns"]),
                *[round(item[k],5) for k in ("q25","median","q75")])]+=1
    if expected != actual:
        raise ValueError(f"{edition} source table differs from its admitted child intervals")
    return {"study":EDITION_IDS[edition],"observed":history["observed"],"comparisons":summaries}


def select(args, families, all_cases):
    if args.case or args.size or args.layout:
        return [c for c in all_cases if (not args.case or c[0] in args.case)
                and (not args.size or c[1] in args.size) and (not args.layout or c[3] in args.layout)]
    if args.original or args.events=="build":
        return all_cases
    # Retain both element types, resident sizes and link orders while shortening the sample schedule.
    chosen=[]
    for kind,n,layout in (("word",4096,"kernel-first"),("owner",65536,"clock-first")):
        candidates=[c for c in all_cases if families[c[0]]["kind"]==kind and c[1]==n and c[3]==layout]
        if candidates:
            chosen.append(candidates[0] if kind=="word" else candidates[-1])
    return chosen


def executable(args, role, family, layout):
    return args.cache/"products"/role/family["kind"]/family["pattern"]/layout


def count(args, raw, job):
    role,kind,pattern,n,layout=job
    path=raw/f"{role}-{kind}-{pattern}-{n}-{layout}.callgrind"
    exe=executable(args,role,dict(kind=kind,pattern=pattern),layout)
    p=subprocess.run(["valgrind","--tool=callgrind","--quiet","--collect-atstart=no",
                      "--toggle-collect=state_query",f"--callgrind-out-file={path}",exe,str(n),"2","1"],
                     env=os.environ|{"LD_BIND_NOW":"1"},text=True,capture_output=True)
    path.with_suffix(".stdout").write_text(p.stdout)
    path.with_suffix(".stderr").write_text(p.stderr)
    if p.returncode or int(p.stdout.split()[0])!=digest(n,pattern):
        raise RuntimeError(f"{job} failed: {p.stderr}")
    ir=int(re.search(r"^summary:\s*(\d+)",path.read_text(),re.M)[1])
    return dict(role=role,kind=kind,pattern=pattern,n=n,layout=layout,guest_Ir=ir,raw="callgrind/"+path.name)


def elapsed(args, clock, families, selected, seed, out, subjects=None):
    spec=importlib.util.spec_from_file_location("historical_slice_clock",clock/"sample_clear.py")
    sampler=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sampler)
    for tag,_,_,layout in selected:
        f=families[tag]
        for side,arm in (("left","vive"),("right","rust")):
            link=out/f"{tag}-{arm}-{layout}"
            if not link.exists():
                link.symlink_to(subjects[tag,side,layout] if subjects else executable(args,f[side],f,layout))
    cpu=args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    target=args.target_ms if args.target_ms is not None else 175 if args.original else 20
    sampler.measure(out,cpu,selected,lambda tag,n,mode:digest(n,families[tag]["pattern"]),
                    target,modes={"vive":0,"rust":0},seed=seed,name="traversal",per_arm_time=True)
    rows=[json.loads(line) for line in (out/"traversal-samples.jsonl").open()]
    by_pid={r["pid"]:r for r in rows}
    groups=[json.loads(line) for line in (out/"traversal-groups.jsonl").open()]
    pairs=defaultdict(list)
    for g in groups:
        if g["accepted"]:
            rates={by_pid[p]["arm"]:by_pid[p]["elapsed_ns"]/by_pid[p]["repeats"] for p in g["pids"]}
            pairs[tuple(g["case"])].append((rates["vive"],rates["rust"]))
    return {"target_ms":target,"seed":seed,"subjects":len(rows),"attempts":len(groups),
            "admitted":sum(g["accepted"] for g in groups),"comparisons":[
                dict(case=case,**families[case[0]],**paired_summary(v)) for case,v in sorted(pairs.items())]}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--edition",choices=(*EDITION_IDS,"frozen"),default="prefix")
    p.add_argument("--events",choices=("elapsed","instructions","placement","build","regrade"),default="elapsed")
    p.add_argument("--repo",type=Path,default=Path(os.environ.get("VIVE_BENCH_CHECKOUT",ROOT)))
    p.add_argument("--cache",type=Path,default=Path("/tmp/vive-split-equality-clock"))
    p.add_argument("--artifacts",type=Path)
    p.add_argument("--original",action="store_true",help="use the complete recorded source, size and layout grid")
    p.add_argument("--case",action="append",help="select a named pair from its result or original record")
    p.add_argument("--size",type=int,action="append")
    p.add_argument("--layout",choices=("clock-first","kernel-first"),action="append")
    p.add_argument("--target-ms",type=float)
    p.add_argument("--seed",type=int)
    p.add_argument("--cpu",type=int)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--issuer",action="append",default=[],metavar="ROLE=CORE")
    p.add_argument("--cc",default=os.environ.get("CC","clang-18"))
    p.add_argument("--cxx",default=os.environ.get("CXX","clang++-18"))
    p.add_argument("--rustc",default=os.environ.get("RUSTC","rustc"))
    p.add_argument("--lake")
    args=p.parse_args()
    if args.events=="regrade":
        if args.edition=="frozen":
            p.error("frozen issuers are a fresh comparison")
        record=regrade(args.edition)
        if args.artifacts:
            args.artifacts.mkdir(parents=True,exist_ok=True)
            (args.artifacts/"result.json").write_text(json.dumps(record,indent=2)+"\n")
        print(record["observed"])
        return
    if platform.system()!="Linux" or platform.machine()!="x86_64":
        p.error("the original pinned CPU, sibling, link-placement and Callgrind observers require Linux x86-64")
    args.cache=args.cache.resolve()
    args.issuers={role:Path(path).resolve() for role,path in (item.split("=",1) for item in args.issuer)}
    families,available,default_seed=cases(args.edition)
    if args.events == "placement":
        if args.edition != "frozen":
            p.error("The cross-language placement control uses --edition frozen.")
        from placement import diagnostic_cases, matched
        available = diagnostic_cases(families, available)
    selected=select(args,families,available)
    if not selected:
        p.error("no recorded input matches these selections")
    measured=list(selected)
    if args.events=="instructions" and args.edition=="prefix":
        families=dict(families)
        for tag,n,mode,layout in selected:
            extra=tag+"-bounded"
            families[extra]=dict(families[tag],left="bounded")
            measured.append((extra,n,mode,layout))
    clock,builds=prepare(args,families,measured)
    if args.events=="build":
        print(f"{len(builds)} checked products, two link placements each, in {args.cache/'products'}")
        return
    out=args.artifacts or Path(tempfile.mkdtemp(prefix=args.edition+"-",dir=args.cache))
    out.mkdir(parents=True,exist_ok=True)
    report={"study":EDITION_IDS.get(args.edition,EDITION_IDS["prefix"]),"edition":args.edition,
            "events":args.events,"original":args.original,"builds":builds}
    if args.events=="instructions":
        raw=out/"callgrind";raw.mkdir(exist_ok=True)
        jobs={(families[tag][side],families[tag]["kind"],families[tag]["pattern"],n,layout)
              for tag,n,_,layout in measured for side in ("left","right")}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            report["observations"]=list(pool.map(lambda job:count(args,raw,job),sorted(jobs)))
    else:
        subjects = None
        if args.events == "placement":
            families, selected, subjects, report["placements"] = matched(args, clock, families, selected, out / "linked")
        report.update(elapsed(args, clock, families, selected, args.seed if args.seed is not None else default_seed,
                              out, subjects))
    (out/"result.json").write_text(json.dumps(report,indent=2)+"\n")
    print(f"{args.edition} {args.events} passed; {out}")


if __name__=="__main__":
    main()
