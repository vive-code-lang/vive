"""Time resident signed big-endian 24-bit AVCodec encode or decode on the original corpus."""
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby, product
from pathlib import Path
from statistics import median
import argparse
import csv
import json
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from products import ACTORS, PORT, RESULTS, ROOT, build, build_lock, stage
from benchmarks.measure import median_interval, orders
from benchmarks.studies.stdlib.child_clock import busy

CORPUS = 327680


def saved(inputs, kind):
    name = "upstream-timings.tsv" if kind=="pair" else "upstream-memcpy-timings.tsv"
    with (inputs/RESULTS/name).open() as stream:
        data = list(csv.DictReader(stream,delimiter="\t"))
    rows = []
    for row in data:
        calls = int(row.get("timed_calls",row.get("calls")))
        size = int(row["samples_per_packet"])
        rows.append({"block":int(row["block"]),"position":int(row["order"]),"direction":row["direction"],
                     "size":size,"arm":"original" if row["program"]=="vive" else row["program"],
                     "cycles":calls*size//CORPUS,"calls":calls,"verified":int(row.get("untimed_verified_samples",row.get("verified_samples"))),
                     "ns":int(row["total_ns"])})
    return rows


def schedule(args, inputs):
    selected = list(product(args.direction or ("encode","decode"),args.size or (160,4096)))
    if args.recorded:
        data = [r for r in saved(inputs,args.kind) if (r["direction"],r["size"]) in selected]
        for _,group in groupby(data,lambda r:(r["block"],r["direction"],r["size"])):
            yield list(group)
        return
    arms = ACTORS[args.kind]
    rng = random.Random(args.seed)
    blocks = 1 if args.check_only else args.blocks or len(arms)
    arrangements = {case:orders(arms,blocks,rng) for case in selected}
    for block in range(blocks):
        rng.shuffle(selected)
        for direction,size in selected:
            yield [{"block":block,"position":pos,"direction":direction,"size":size,"arm":arm,"cycles":args.cycles}
                   for pos,arm in enumerate(next(arrangements[direction,size]))]


def summarize(kind, rows):
    pairs = {"pair":(("original","stock"),),"memcpy":(("original","stock"),("direct","stock"),("direct","original")),
             "frozen":(("after","before"),("after","cpp"),("after","rust")),
             "counted":(("counted","after"),("counted","cpp"),("counted","rust"))}[kind]
    out = []
    for direction,size in sorted({(r["direction"],r["size"])for r in rows}):
        subset = [r for r in rows if (r["direction"],r["size"])==(direction,size)]
        values = {(r["block"],r["arm"]):r["ns"]/r["calls"] for r in subset}
        blocks = sorted({r["block"] for r in subset})
        for left,right in pairs:
            ratios = [values[b,left]/values[b,right]for b in blocks]
            out.append({"direction":direction,"size":size,"numerator":left,"denominator":right,
                        "median":median(ratios),"median_interval95":median_interval(ratios),
                        "numerator_ns_per_call":median(values[b,left]for b in blocks),
                        "denominator_ns_per_call":median(values[b,right]for b in blocks),"blocks":len(blocks)})
    return out


def profiles(args, actors, work):
    jobs = list(product(args.direction or ("encode","decode"), args.size or (160,4096), actors))
    def one(job):
        direction,size,arm = job
        symbol = "vive_"+direction+"_s24be"
        output = work/f"{arm}-{direction}-{size}.callgrind"
        process = subprocess.run([args.valgrind,"--tool=callgrind","--collect-atstart=no",
                                  "--toggle-collect="+symbol,"--branch-sim=yes","--callgrind-out-file="+str(output),
                                  actors[arm].image,direction,str(size),"1"],check=True,capture_output=True,text=True)
        _, calls, checked = map(int,process.stdout.split())
        if checked!=CORPUS or calls*size!=CORPUS:
            raise ValueError((arm,direction,size,calls,checked))
        lines=output.read_text().splitlines()
        events=next(line.split()[1:]for line in lines if line.startswith("events:"))
        totals=next(line.split()[1:]for line in lines if line.startswith("totals:"))
        totals.extend(["0"]*(len(events)-len(totals)))
        counts=dict(zip(events,map(int,totals),strict=True))
        if not counts["Ir"]:
            raise ValueError(f"No marked instructions inside {symbol}")
        return {"arm":arm,"direction":direction,"size":size,"symbol":symbol,"preflight_samples":checked,
                "timed_samples":calls*size,"events":counts}
    with ThreadPoolExecutor(args.jobs) as pool:
        return list(pool.map(one,jobs))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("kind",choices=ACTORS)
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--cache",type=Path,default=Path(tempfile.gettempdir())/"vive-resident-pcm24")
    p.add_argument("--work",type=Path)
    p.add_argument("--products",type=Path,help="existing source-built pcm24_build.py SDK directory")
    p.add_argument("--retained-images",type=Path,help="original Mac stock/vive/direct-control program directory")
    p.add_argument("--archive",type=Path,help="original FFmpeg 8.1.1 Git source archive")
    p.add_argument("--native-c",type=Path,help="built historical 88f4d5bec issuer")
    p.add_argument("--before-core",type=Path)
    p.add_argument("--after-core",type=Path)
    p.add_argument("--issued-maps",type=Path,help="reuse the four checked C units from a completed frozen source build")
    p.add_argument("--lake",default="lake")
    p.add_argument("--jobs",type=int,default=8)
    p.add_argument("--cc",default=os.environ.get("CC") or shutil.which("clang-18") or "clang")
    p.add_argument("--cxx",default=os.environ.get("CXX") or shutil.which("clang++-18") or "clang++")
    p.add_argument("--rustc",default=os.environ.get("RUSTC","rustc"))
    p.add_argument("--stage-only",action="store_true")
    p.add_argument("--history",action="store_true")
    p.add_argument("--recorded",action="store_true",help="repeat the exact original 16-pair or 18-triple tape")
    p.add_argument("--check-only",action="store_true",help="check one complete packet corpus per role and shape")
    p.add_argument("--direction",choices=("encode","decode"),action="append")
    p.add_argument("--size",type=int,choices=(160,4096),action="append")
    p.add_argument("--instructions",action="store_true",help="mark each checked packet export across the preflight and one timed pass")
    p.add_argument("--valgrind",default="valgrind")
    p.add_argument("--cycles",type=int,default=1)
    p.add_argument("--blocks",type=int)
    p.add_argument("--seed",type=int,default=20261027)
    p.add_argument("--cpu",type=int)
    p.add_argument("--sibling",type=int)
    args=p.parse_args()
    if args.kind in ("frozen","counted") and (args.history or args.recorded):
        p.error("the historical process tapes belong to pair and memcpy")
    if args.instructions and args.kind not in ("frozen","counted"):
        p.error("--instructions measures the shared checked ABI in frozen or counted")
    if args.recorded and args.check_only:
        p.error("choose the complete recorded clock or a single functional batch")
    args.repo=args.repo.resolve();args.cache=args.cache.resolve()
    with build_lock(args.cache):
        inputs=stage(args)
        if args.history:
            rows=saved(inputs,args.kind);print(json.dumps({"children":len(rows),"ratios":summarize(args.kind,rows)},indent=2));return
        actors=build(args,inputs)
    if args.stage_only:
        print(inputs);return
    work=(args.work or Path(tempfile.mkdtemp(prefix="vive-resident-pcm24-"))).resolve()
    work.mkdir(parents=True,exist_ok=True)
    if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
    if args.instructions:
        rows=profiles(args,actors,work)
        (work/"report.json").write_text(json.dumps({"kind":args.kind,"measurement":"checked export instructions","profiles":rows},indent=2)+"\n")
        print(f"{len(rows)} checked packet profiles\n{work/'report.json'}");return
    admitted=[];rejected=0;begin=time.monotonic()
    with (work/"attempts.jsonl").open("w",buffering=1) as journal:
        for group in schedule(args,inputs):
            for attempt in range(1,21):
                initial=busy(args.sibling);rows=[]
                for job in group:
                    op,size,cycles=job["direction"],job["size"],job["cycles"]
                    start=time.monotonic_ns()
                    ns,calls,verified=actors[job["arm"]].run(op,size,cycles)
                    if verified!=CORPUS or calls*size!=verified*cycles:
                        raise ValueError((op,size,cycles,calls,verified))
                    rows.append({**job,"calls":calls,"verified":verified,"ns":ns,"process_ns":time.monotonic_ns()-start})
                end=busy(args.sibling);ticks=None if initial is None else end-initial
                journal.write(json.dumps({"attempt":attempt,"sibling_busy_ticks":ticks,"rows":rows},separators=(",",":"))+"\n")
                if not ticks:
                    admitted.extend(rows);break
                rejected+=1
            else:
                raise RuntimeError(f"no quiet sibling admission for {op} {size}")
    result={"port":PORT,"kind":args.kind,"host":platform.platform(),"cpu":args.cpu,"sibling":args.sibling,
            "recorded":args.recorded,"checked_only":args.check_only,"seed":args.seed,"seconds":time.monotonic()-begin,
            "issued_maps":str(args.issued_maps) if args.issued_maps else None,
            "products":{k:{"image":str(v.image),"observer":str(v.observer)if v.observer else None}for k,v in actors.items()},
            "rejected_groups":rejected,"rows":admitted,"ratios":[] if args.check_only else summarize(args.kind,admitted)}
    (work/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(admitted)} AVCodec batches, {sum(r['calls']for r in admitted):,} timed calls in {result['seconds']:.2f}s\n{work/'report.json'}")


if __name__=="__main__":
    main()
