"""Time matched AIFF PCM stream-copy commands after byte qualification."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
import random
from runpy import run_path
import statistics
import subprocess
import time

oracle=run_path(str(Path(__file__).with_name("check.py")))
PIN,command=oracle["PIN"],oracle["command"]


def run(argv, data=None, capture=False):
    p=subprocess.run(argv,input=data,stdout=subprocess.PIPE if capture else subprocess.DEVNULL,
                     stderr=subprocess.PIPE,check=True,timeout=60)
    return p.stdout


def timed(argv):
    start=time.perf_counter_ns()
    run(argv)
    return time.perf_counter_ns()-start


def summary(values):
    q=statistics.quantiles(values,n=4,method="inclusive")
    return {"median":statistics.median(values),"q1":q[0],"q3":q[2]}


def benchmark(stock,app,work,pairs,seed):
    work.mkdir(parents=True,exist_ok=True)
    cases={}
    for frames in (4097,262147,2097153):
        size=frames*4
        raw=work/f"{frames}.s16be"
        pattern=bytes((j*157+j//2*11+95)&255 for j in range(4096))
        raw.write_bytes((pattern*((size+4095)//4096))[:size])
        source=work/f"{frames}.aiff"
        output=work/f"{frames}-out.aiff"
        mux=lambda exe,dest:command(exe,raw,dest,"s16be","aiff",rate=48000,channels=2)
        run(mux(stock,source));run(mux(app,output))
        assert source.read_bytes()==output.read_bytes()
        demux=lambda exe:command(exe,source,"pipe:1","aiff","s16be")
        assert run(demux(stock),capture=True)==run(demux(app),capture=True)==raw.read_bytes()
        for name,argv in (("mux",lambda exe:mux(exe,output)),("demux",demux)):
            cases[f"{name}-{frames}"]={"pcm_bytes":size,"argv":dict(stock=argv(stock),vive=argv(app)),
                                      "observations":[]}
    # Warm each actual command, then interleave cells. Each cell independently
    # has the same number of stock-first and Vive-first blocks.
    rng=random.Random(seed)
    orders={k:rng.sample(["stock","vive"]*(pairs//2),pairs) for k in cases}
    for row in cases.values():
        for arm in ("stock","vive"):run(row["argv"][arm])
    started=datetime.now(timezone.utc).isoformat()
    for block in range(pairs):
        for key in rng.sample(sorted(cases),len(cases)):
            row=cases[key];first=orders[key][block];second="vive" if first=="stock" else "stock"
            row["observations"].append([block,first,timed(row["argv"][first]),timed(row["argv"][second])])
    ended=datetime.now(timezone.utc).isoformat()
    for row in cases.values():
        stock_ns=[];vive_ns=[]
        for _,first,t0,t1 in row["observations"]:
            s,v=(t0,t1) if first=="stock" else (t1,t0)
            stock_ns.append(s);vive_ns.append(v)
        row["stock_ns"]=summary(stock_ns);row["vive_ns"]=summary(vive_ns)
        row["paired_stock_over_vive"]=summary([s/v for s,v in zip(stock_ns,vive_ns)])
        def portable(args):
            return ["$STOCK/ffmpeg" if x==stock else "$BUILD/vive-aiff" if x==app
                    else str(x).replace(str(work),"$WORK") for x in args]
        row["argv"]={arm:portable(argv) for arm,argv in row["argv"].items()}
    return {"utc_start":started,"utc_end":ended,"platform":platform.platform(),"machine":platform.machine(),
            "stock_pin":PIN,"stock_version":run([stock,"-version"],capture=True).decode().splitlines()[0],
            "pairs_per_case":pairs,"order_seed":seed,"observations_columns":["block","first","first_ns","second_ns"],
            "timing":"Whole command including launch, open, transfer and close. Mux rewrites a warm-cache seekable output. Demux sends pipe:1 to /dev/null. No fsync.",
            "cases":cases}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build",type=Path,required=True)
    p.add_argument("--app",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--report",type=Path,required=True)
    p.add_argument("--pairs",type=int,default=16)
    p.add_argument("--seed",type=int,default=8071)
    a=p.parse_args()
    if a.pairs<4 or a.pairs%2:p.error("--pairs must be an even integer of at least four")
    r=benchmark((a.stock_build/"ffmpeg").resolve(),a.app.resolve(),a.work.resolve(),a.pairs,a.seed)
    a.report.write_text(json.dumps(r,indent=2)+"\n")
    for name,row in r["cases"].items():
        print(f"{name}: {row['stock_ns']['median']/1e6:.3f} ms stock, {row['vive_ns']['median']/1e6:.3f} ms checked")
