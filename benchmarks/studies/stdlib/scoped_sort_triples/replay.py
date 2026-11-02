"""Replay the previous/selected/Clang++ scoped-sort triples and separate shipping controls."""
import argparse
import collections
import gzip
import itertools
import json
import os
from pathlib import Path
import random
import re
import statistics
import subprocess
import tempfile
import sys
import time

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent / "scoped_sort"
sys.path.insert(0, str(COMMON))
from build import CFLAGS, ROOT, DECL, WINDOW, core, products
from clocks import observe
from model import expected
from run import check

HISTORICAL = ("original", "candidate", "cpp")
SHIPPING = ("before", "after", "cpp", "rust")


def data(name):
    return json.loads(gzip.decompress((HERE / name).read_bytes()))


def grade(record):
    groups = collections.defaultdict(list)
    for g in record["raw"]:
        groups[g["n"], g["shape"], g["direction"]].append(g)
    for row in record["result"]["rows"]:
        frame = groups[row["n"], row["shape"], row["direction"]]
        if {tuple(g["order"]) for g in frame} != set(itertools.permutations(HISTORICAL)):
            raise ValueError("Each original cell must include every triple order")
        med = {arm: statistics.median(g["ns_per_sort"][arm] for g in frame) for arm in HISTORICAL}
        quot = [g["ns_per_sort"]["candidate"] / g["ns_per_sort"]["original"] for g in frame]
        if med != row["median_ns"] or statistics.median(quot) != row["paired_candidate_over_original"] or [min(quot), max(quot)] != row["paired_range"]:
            raise ValueError(("The original triple summary changed", row))
        cpp_quot = [g["ns_per_sort"]["candidate"] / g["ns_per_sort"]["cpp"] for g in frame]
        if row["candidate_over_cpp"] != statistics.median(cpp_quot):
            raise ValueError(("Original C++ comparison changed", row))
    for row in record["guest"]["rows"]:
        _, digest, _ = expected(row["n"], 0, 1, row["shape"], row["direction"])
        if digest != row["result"]: raise ValueError("Original guest-count output differs from the full model")
    return dict(cells=len(groups), triples=len(record["raw"]), children=3*len(record["raw"]),
                repetitions=sum(3*g["repetitions"] for g in record["raw"]), instruction_rows=len(record["guest"]["rows"]),
                original_guest_counts=3*len(record["guest"]["rows"]))


def triple_core(args):
    if args.triple_core:return args.triple_core.resolve()
    folder=args.cache/"issuers/scoped-triples";sdk=folder/"core"
    if (sdk/".lake/build/bin/nativeC").is_file():return sdk
    folder.mkdir(parents=True,exist_ok=True);spec=data("issuer-patch.json.gz")
    with tempfile.TemporaryFile() as f:
        subprocess.run(["git","-C",args.repo,"archive",spec["base"],"core"],stdout=f,check=True)
        f.seek(0);subprocess.run(["tar","-xf","-","-C",folder],stdin=f,check=True)
    subprocess.run(["git","apply","--whitespace=nowarn","-"],input=spec["patch"].encode(),cwd=folder,
                   env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(folder.parent.resolve())),check=True)
    subprocess.run([args.lake,"build","nativeC"],cwd=sdk,check=True)
    return sdk


def emit(args,role,direction,out,unit,capture):
    graph=data("checked-sources.json.gz");kind="instructions" if role=="reference"else role
    folder=out/"graph"
    for path,blob in graph["roles"]["triples/"+kind]["files"].items():
        target=folder/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(graph["git_blobs"][blob])
    src=folder/"core/bench/slice-bound-sort/probe.vive"
    text=src.read_text().replace("private record Ascending",DECL+"private record Ascending").replace(
        "  split.call sort_half<P> vec cut policy which else failed",WINDOW)
    if capture:
        text=text.replace("private record Ascending","private foreign trusted nounwind proc capture c sort_capture_word in value:word ok = err =\n\nprivate record Ascending")
        text=text.replace("  mul h h 33","  call capture value -> observed observed\nobserved:\n  mul h h 33")
    timed=src.with_name("timed.vive");timed.write_text(text)
    sdk=core(args,"historical") if role=="reference"else triple_core(args)
    with unit.open("wb")as f:
        subprocess.run([sdk/".lake/build/bin/nativeC","export",timed,"words_"+direction,
                        "vive_sort_case","--trust-foreign-module",timed],stdout=f,check=True)
    return sdk


def source_product(args, role, direction, capture=False):
    out = args.cache / "triples-source" / role / direction / ("capture" if capture else "timed")
    program = out / "program"
    if program.exists(): return program, out / "body.o"
    out.mkdir(parents=True, exist_ok=True)
    body = out / "body.o"
    cc = args.cxx if role == "cpp" else args.cc
    if role == "cpp":
        text = (HERE / "stock.cc").read_text()
        if capture:
            text = '#include <cstdint>\nextern "C" bool sort_capture_word(std::uint64_t);\n' + text.replace(
                "result = result * 33 + *it;", "{ sort_capture_word(*it); result = result * 33 + *it; }")
        unit = out / "stock.cc";unit.write_text(text)
        subprocess.run([cc, *CFLAGS, "-std=c++17", *(["-DDESCENDING"] if direction == "descending" else []),"-c", unit, "-o", body], check=True)
    else:
        unit=out/("words_"+direction+".c");sdk=emit(args,role,direction,out,unit,capture)
        subprocess.run([cc,*CFLAGS,"-std=c11","-I",sdk/"runtime","-c",unit,"-o",body],check=True)
    driver = out / "host.o"
    subprocess.run([args.cc, *CFLAGS, "-std=c11", "-c", COMMON / ("capture.c" if capture else "clock_host.c"), "-o", driver], check=True)
    subprocess.run([cc, *CFLAGS, driver, body, "-lm", "-ldl", "-pthread", "-o", program], check=True)
    return program, body


def program(args, role, direction, capture=False):
    if role in HISTORICAL or role=="reference": return source_product(args, role, direction, capture)
    result = products(args, "orientation", role, direction, capture=capture)
    exe = result["capture" if capture else "clock-first"]
    return exe, exe.parent / ("words_" + direction + ".a" if role == "rust" else "body.o")


def count(args, role, direction, n, shape, interval, body, digest):
    out = args.cache / "triples-source" / role / direction / "marked"
    out.mkdir(parents=True, exist_ok=True)
    exe = out / "counter"
    if not exe.exists():
        driver = out / "word_host.o"
        subprocess.run([args.cc,*CFLAGS,"-std=c11","-DPROFILE","-c",HERE/"counter.c","-o",driver],check=True)
        objects=[driver,body] if role=="rust"else [body,driver]
        subprocess.run([args.cxx if role=="cpp"else args.cc,*CFLAGS,*objects,*(["-ldl","-lm","-pthread"] if role=="rust" else []),"-o",exe],check=True)
    path=out/f"{interval}-{n}-{shape}.callgrind"
    env=os.environ.copy()
    if interval=="sort":env["VIVE_SORT_ONLY"]="1"
    else:env.pop("VIVE_SORT_ONLY",None)
    value=subprocess.check_output(["valgrind","--tool=callgrind","--instr-atstart=no","--callgrind-out-file="+str(path),exe],
                                  input=f"{n} 0 1 {shape}\n",stderr=subprocess.DEVNULL,env=env,text=True)
    if tuple(map(int,value.split()))!=(1,digest):raise ValueError("Marked output changed")
    total=int(next(l.split()[1]for l in path.read_text().splitlines()if l.startswith("totals:")))
    if total<=0:raise ValueError("Empty marked interval")
    return total


def collect(args):
    record = data("original.json.gz")
    graded = grade(record)
    os.sched_setaffinity(0, {args.cpu})
    rows = [r for r in record["result"]["rows"] if args.profile=="original" or r["n"]==4096 and r["shape"] in (3,4)]
    requested = set()
    for cohort in args.cohorts: requested.update(SHIPPING if cohort=="shipping" else HISTORICAL)
    # Rust was a historical instruction control. It participates only in the shipping elapsed series.
    if not args.skip_counters: requested.update(("rust","reference"))
    paths, checks, counts = {}, [], []
    for row in rows:
        n, shape, di = row["n"], row["shape"], row["direction"]
        case = (n,0,1,shape)
        for role in sorted(requested):
            exe, body = program(args, role, di)
            paths[role,di] = exe
            capture, _ = program(args, role, di, True)
            proof = check(capture, case, di)
            checks.append(dict(role=role, direction=di, **proof))
            if not any(p["role"]==role and p["direction"]==di and not p["ok"] for p in checks):
                checks.append(dict(role=role,direction=di,**check(capture,(17,18,1,3),di)))
            if not args.skip_counters:
                for interval in ("sort","whole"):
                    counts.append(dict(role=role,n=n,shape=shape,direction=di,interval=interval,
                                       Ir=count(args,role,di,n,shape,interval,body,proof["digest"])))
    series = []
    for cohort in args.cohorts:
        wanted = {(r["n"],r["shape"],r["direction"]) for r in rows}
        jobs = [g for g in record["raw"] if (g["n"],g["shape"],g["direction"]) in wanted and g["block"] < args.blocks]
        if args.seed is not None: random.Random(args.seed).shuffle(jobs)
        groups=[]; cursor=0
        while cursor < len(jobs):
            g=jobs[cursor];n,shape,di=g["n"],g["shape"],g["direction"]
            order = g["order"]
            if cohort=="shipping":
                arms=list(SHIPPING);k=g["block"]%4;order=arms[k:]+arms[:k]
                if g["block"]//4%2:order=order[::-1]
            obs=[]
            _,gold,_=expected(n,0,1,shape,di)
            for role in order:
                exe=paths[role,di] if cohort!="recovered" else args.archived_products/(di+"-"+role)
                obs.append(dict(role=role,**observe(args,exe,(n,0,1,shape),max(1,g["repetitions"]//args.batch_divisor),gold)))
            accepted=all(x["sibling_ticks"] in (0, None) for x in obs)
            groups.append(dict(block=g["block"],n=n,shape=shape,direction=di,order=order,accepted=accepted,observations=obs))
            if not accepted:jobs.append(g)
            cursor+=1
        series.append(dict(cohort=cohort,groups=groups))
    return dict(profile=args.profile,original=graded,checks=checks,counters=counts,series=series,cpu=args.cpu,
                sibling=args.sibling,seed=args.seed,batch_divisor=args.batch_divisor)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--profile",choices=("bounded","original"),default="bounded")
    p.add_argument("--cohorts",nargs="+",choices=("historical","shipping","recovered"),default=["historical","shipping"])
    p.add_argument("--blocks",type=int)
    p.add_argument("--batch-divisor",type=int,default=1)
    p.add_argument("--seed",type=int)
    p.add_argument("--archived-products",type=Path)
    p.add_argument("--skip-counters",action="store_true")
    p.add_argument("--cpu",type=int)
    p.add_argument("--sibling",type=int)
    p.add_argument("--cache",type=Path,default=ROOT/".research-cache/benchmarks/scoped-sort")
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--cc",default="clang");p.add_argument("--cxx",default="clang++");p.add_argument("--rustc",default="rustc");p.add_argument("--lake",default="lake")
    for role in ("historical","before","after","triple"):p.add_argument("--"+role+"-core",type=Path)
    p.add_argument("--out","--output",type=Path)
    a=p.parse_args()
    if a.cpu is None:a.cpu=min(os.sched_getaffinity(0))
    if a.sibling is None:
        peers=Path(f"/sys/devices/system/cpu/cpu{a.cpu}/topology/thread_siblings_list").read_text().strip().split(",")
        ids = []
        for spec in peers:
            bounds = [int(x) for x in spec.split("-")]
            ids.extend(range(bounds[0], bounds[-1] + 1))
        a.sibling=next((cpu for cpu in ids if cpu!=a.cpu),None)
    if a.blocks is None:a.blocks=6 if a.profile=="original" else 2
    t=time.monotonic();result=collect(a);result["study_seconds"]=time.monotonic()-t
    output=json.dumps(result,separators=(",",":"))+"\n"
    if a.out:a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(output)
    else:print(output,end="")
