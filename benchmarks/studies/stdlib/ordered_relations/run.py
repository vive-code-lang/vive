"""Compare complete BTreeSet construction, relation or extrema queries, and teardown."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from itertools import groupby, product
from pathlib import Path
from statistics import median, quantiles
import argparse
import gzip
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import ARMS, HERE, ROOT, prepare
from benchmarks.measure import median_interval, orders
from benchmarks.studies.stdlib.child_clock import observe


@cache
def original():
    with gzip.open(HERE/"original.json.gz","rt") as saved:
        return json.load(saved)


def oracle(n, mode):
    return original()["digests"][str(n)][str(mode)]


def cases(args):
    sizes = args.size or ((4096,65536) if args.full else (4096,))
    defaults = (6,7,8,9) if args.kind=="shipping" else (0,1,4,5,6,7)
    if args.kind=="resident":
        defaults = (1,3,7)
    modes = args.mode or (range(12) if args.full else defaults)
    return list(product(sizes,modes))


def bounded(args, arms):
    inputs = cases(args)
    for n,mode in inputs:
        yield [dict(n=n,mode=mode,arm=arm,reps=1,stage="check",block=None,position=i) for i,arm in enumerate(arms)]
    if args.check_only:
        return
    rng = random.Random(args.seed)
    schedule = {case:orders(arms,args.blocks,rng) for case in inputs}
    for block in range(args.blocks):
        order = inputs.copy()
        rng.shuffle(order)
        for n,mode in order:
            yield [dict(n=n,mode=mode,arm=arm,reps=args.repetitions,stage="full",block=block,position=i)
                   for i,arm in enumerate(next(schedule[n,mode]))]


def recorded(args):
    cohort = "quiet" if args.confirmation else args.kind
    rows = original()["schedules"][cohort]
    if cohort=="quiet":
        rows = [r for r in rows if r["accepted"]]
    selected = {(n,m) for n in (args.size or (4096,65536)) for m in (args.mode or range(12))}
    rows = [r for r in rows if (r["n"],r["mode"]) in selected]
    def key(r):
        return r["n"],r["mode"],r["stage"],r.get("block"),r.get("attempt")
    for _, group in groupby(rows,key):
        yield [{k:r.get(k) for k in ("n","mode","arm","reps","stage","block","position")} for r in group]


def comparisons(kind):
    if kind=="variants": return (("split","baseline"),("split","endpoints"),("endpoints","baseline"))
    if kind=="selected": return (("split","rust"),("split","gxx"))
    if kind=="shipping": return (("after-current","before-current"),("probe","split"),("after-direct","after-current"),
                                 ("after-current","rust"),("after-current","cpp"))
    if kind=="resident": return (("after-current","before-current"),("after-current","rust"),("after-current","cpp"))
    if kind=="first": return (("endpoints","baseline"),("endpoints","rust"),("endpoints","gxx"))
    return (("after-split","before-split"),("after-baseline","before-baseline"),("after-endpoints","before-endpoints"),
            ("after-split","after-baseline"),("after-split","after-endpoints"),("after-split","rust"),("after-split","cpp"))


def summarize(rows, pairs):
    cells = defaultdict(dict)
    for r in rows:
        if r["stage"]=="full":
            cells[r["n"],r["mode"]][r["block"],r["arm"]] = r["region_ns"]/r["calls"]
    result = []
    for (n,mode), cell in sorted(cells.items()):
        blocks = sorted({key[0] for key in cell})
        for lhs,rhs in pairs:
            ratios = [cell[block,lhs]/cell[block,rhs] for block in blocks]
            q = quantiles(ratios,n=4,method="inclusive") if len(ratios)>1 else ratios*3
            result.append({"n":n,"mode":mode,"numerator":lhs,"denominator":rhs,"blocks":len(ratios),
                           "median":median(ratios),"q25":q[0],"q75":q[2],"median_interval95":median_interval(ratios)})
    return result


def timed(args, programs, work):
    groups = recorded(args) if args.recorded else bounded(args,ARMS[args.kind])
    accepted = []
    rejected = 0
    with (work/"attempts.jsonl").open("w",buffering=1) as journal:
        for block in groups:
            for attempt in range(1,21):
                trial = []
                for job in block:
                    n,mode,arm = job["n"],job["mode"],job["arm"]
                    data = observe(args,programs[arm],(n,mode),job["reps"],oracle(n,mode))
                    trial.append({**job,**data})
                quiet = args.sibling is None or all(r["sibling_ticks"]==0 for r in trial)
                admitted = quiet and (not args.confirmation or all(r["cpu_wall"]>=.98 for r in trial))
                journal.write(json.dumps({"attempt":attempt,"admitted":admitted,"rows":trial},separators=(",",":"))+"\n")
                if admitted:
                    accepted.extend(trial)
                    break
                rejected += 1
            else:
                raise RuntimeError(f"CPU {args.cpu} had no admitted matched group for {n} keys, mode {mode}. See {journal.name}")
    return {"rows":accepted,"rejected_groups":rejected,"ratios":summarize(accepted,comparisons(args.kind))}


def instruction_profiles(args, programs, work):
    directory = work/"profiles"
    directory.mkdir(exist_ok=True)
    inputs = cases(args) if args.mode or args.size or args.full else [(4096,mode) for mode in range(6)]
    def one(job):
        n,mode,arm = job
        symbol = "run_set_relations" if arm in ("rust","cpp","gxx") else "vive_set_relations"
        path = directory/f"{arm}-{n}-{mode}.callgrind"
        toggle = [] if args.kind=="resident" else ["--toggle-collect="+symbol]
        proc = subprocess.run([args.valgrind,"--tool=callgrind","--collect-atstart=no",
                               *toggle,"--branch-sim=yes","--dump-instr=yes",
                               "--callgrind-out-file="+str(path),programs[arm],str(n),str(mode),"1"],
                              check=True,text=True,capture_output=True)
        digest = int(proc.stdout.split()[0])
        if digest!=oracle(n,mode):
            raise ValueError((arm,n,mode,digest))
        lines = path.read_text().splitlines()
        events = next(line.split()[1:] for line in lines if line.startswith("events:"))
        totals = next(line.split()[1:] for line in lines if line.startswith("totals:"))
        # Callgrind omits trailing zero fields when a marked interval never branches indirectly.
        totals.extend(["0"]*(len(events)-len(totals)))
        counters = dict(zip(events,map(int,totals),strict=True))
        if not counters["Ir"]:
            raise ValueError(f"No instructions collected inside {symbol} for {arm}")
        return {"arm":arm,"n":n,"mode":mode,"symbol":"ordered_query_begin/end" if args.kind=="resident" else symbol,"digest":digest,"events":counters}
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(one,((n,m,arm) for n,m in inputs for arm in programs)))
    return {"profiles":rows}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("kind",choices=ARMS)
    p.add_argument("--history",action="store_true",help="print the retained numerical tables and process counts")
    p.add_argument("--stage-only",action="store_true",help="restore the source roles without compiling")
    p.add_argument("--check-only",action="store_true",help="run one complete graded invocation of each selected arm")
    p.add_argument("--recorded",action="store_true",help="run the original child order and calibrated repetition counts")
    p.add_argument("--confirmation",action="store_true",help="repeat the six original large active cases with the original CPU/wall and sibling admission")
    p.add_argument("--instructions",action="store_true",help="mark one complete history with Callgrind")
    p.add_argument("--full",action="store_true",help="run all 24 recorded size/mode pairs")
    p.add_argument("--size",type=int,choices=(4096,65536),action="append")
    p.add_argument("--mode",type=int,choices=range(12),action="append")
    p.add_argument("--repetitions",type=int,default=2)
    p.add_argument("--blocks",type=int,default=3)
    p.add_argument("--seed",type=int,default=711179)
    p.add_argument("--cpu",type=int)
    p.add_argument("--sibling",type=int)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--valgrind",default="valgrind")
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--cache",type=Path,default=Path(tempfile.gettempdir())/"vive-ordered-relation-variants")
    p.add_argument("--work",type=Path)
    p.add_argument("--lake",default="lake")
    p.add_argument("--original-core",type=Path)
    p.add_argument("--before-core",type=Path)
    p.add_argument("--after-core",type=Path)
    p.add_argument("--cc",default=os.environ.get("CC") or shutil.which("clang-18") or "clang")
    p.add_argument("--cxx",default=os.environ.get("CXX") or shutil.which("clang++-18") or "clang++")
    p.add_argument("--gcc",default="gcc-13")
    p.add_argument("--gxx",default="g++-13")
    p.add_argument("--rustc",default=os.environ.get("RUSTC","rustc"))
    args=p.parse_args()
    if args.history:
        saved=original()
        print(json.dumps({"tables":saved["tables"],"children":{k:len(v)for k,v in saved["schedules"].items()},
                          "marked":saved["profiles"]},indent=2))
        return
    if args.confirmation:
        if args.kind!="selected" or args.sibling is None:
            p.error("--confirmation requires the selected study and a parked Linux --sibling")
        args.recorded=True
    if args.recorded and (args.kind in ("frozen","shipping","resident") or args.check_only or args.instructions):
        p.error("--recorded replays a complete historical clock; choose a historical study without --check-only or --instructions")
    args.repo=args.repo.resolve();args.cache=args.cache.resolve()
    inputs, programs=prepare(args)
    if args.stage_only:
        print(inputs)
        return
    work=(args.work or Path(tempfile.mkdtemp(prefix="vive-ordered-relations-"))).resolve()
    work.mkdir(parents=True,exist_ok=True)
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    start=time.monotonic()
    report=instruction_profiles(args,programs,work) if args.instructions else timed(args,programs,work)
    report.update({"kind":args.kind,"recorded":args.recorded,"confirmation":args.confirmation,"cpu":args.cpu,
                   "sibling":args.sibling,"seed":args.seed,"elapsed_seconds":time.monotonic()-start})
    (work/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(report.get('rows',report.get('profiles',[])))} checked observations in {report['elapsed_seconds']:.2f}s")
    print(work/"report.json")


if __name__=="__main__":
    main()
