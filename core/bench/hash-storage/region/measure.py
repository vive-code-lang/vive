"""Measure clear inside a fully initialized hash-table lifetime."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from measure import ARMS, CORE, KINDS, LAYOUTS, SIZES, measure, model, prepare
from bench.algorithms.measure import CLOCK
from paired_lifecycle import write_ratios

MODES = (0,1,3,4)
SEED = 809327


def build(out, kinds=KINDS, arms=ARMS):
    cc = os.environ.get("CC","clang")
    rust = os.environ.get("RUSTC","rustc")
    flags = ["-O3","-std=c11","-march=x86-64-v3"]
    rflags = ["--edition=2021","--crate-type=staticlib","-Copt-level=3","-Ctarget-cpu=x86-64-v3","-Cpanic=abort","--cfg","hash_region"]
    out.mkdir(parents=True)
    timer = out/"clock.o"
    sp.run([cc,*flags,"-c",HERE/"clock.c","-o",timer],check=True)
    if "cpp" in arms:
        cxx = os.environ.get("CXX", "c++")
        cpp = out/"cpp-words.o"
        sp.run([cxx,"-std=c++20","-O3","-march=x86-64-v3","-c",HERE/"clock.cpp","-o",cpp],check=True)
    for kind in kinds:
        src=out/(kind+"-source")
        prepare(src,kind,clock=HERE/"clock.vive")
        obj,stock=out/(kind+".o"),out/(kind+"-rust.a")
        unit=out/(kind+".c")
        unit.write_bytes(sp.check_output([CORE/".lake/build/bin/nativeC","export",src/"workload.vive",kind,
                                         "vive_"+kind,"--trust-foreign-module",HERE/"clock.vive"]))
        sp.run([cc,*flags,"-I",CORE/"runtime","-DVIVE_OBSERVE=0","-c",unit,"-o",obj],check=True)
        sp.run([rust,*rflags,src/"clock.rs","-o",stock],check=True)
        programs = [("vive",obj,"vive_"+kind,cc),("rust",stock,"run_"+kind,cc)]
        if "cpp" in arms:
            programs.append(("cpp",cpp,"run_"+kind,cxx))
        for arm,body,symbol,linker in programs:
            driver=out/(kind+"-"+arm+"-driver.o")
            sp.run([cc,*flags,"-DPREPARE=register_clock","-DKERNEL="+symbol,"-c",CLOCK/"driver.c","-o",driver],check=True)
            for layout in LAYOUTS:
                inputs=[driver,timer,body] if layout=="clock-first" else [body,timer,driver]
                sp.run([linker,"-Wl,-u,"+symbol,*inputs,"-pthread","-lm","-ldl","-o",out/f"{kind}-{arm}-{layout}"],check=True)
    env=dict(source=sp.check_output(["git","-C",CORE,"rev-parse","HEAD"],text=True).strip(),
             cc=sp.check_output([cc,"--version"],text=True).splitlines()[0],
             rust=sp.check_output([rust,"-vV"],text=True),cflags=flags,rustflags=rflags)
    if "cpp" in arms:
        env["cxx"] = sp.check_output([cxx,"--version"],text=True).splitlines()[0]
    (out/"environment.json").write_text(json.dumps(env,indent=2)+"\n")


def controls(out, kinds=KINDS, arms=ARMS):
    events=out/"control-intervals";events.mkdir()
    counts=0
    for kind,arm,n,mode,layout in product(kinds,arms,(0,1,4,17,*SIZES),MODES,LAYOUTS):
        proc=sp.Popen([out/f"{kind}-{arm}-{layout}",str(n),str(mode),"3"],stdout=sp.PIPE,stderr=sp.PIPE,text=True,
                      env=os.environ|{"VIVE_CLEAR_INTERVALS":str(events)})
        stdout,stderr=proc.communicate()
        digest,wall=map(int,stdout.split())
        intervals,ns=map(int,(events/f"{proc.pid}.tsv").read_text().split())
        assert not proc.returncode and not stderr and digest == model(n,mode)[0]*3 % (1<<64)
        assert intervals==3 and 0 < ns <= wall
        counts+=1
    print(counts,"native/stock controls with three matched clear brackets each")


def grade(out, baselines=("rust",)):
    # Keep the complete lifecycle timings for calibration and reconstruct a
    # second table using only the brackets belonging to those same admitted PIDs.
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        (d/"region-groups.jsonl").write_bytes((out/"lifetime-groups.jsonl").read_bytes())
        with (d/"region-samples.jsonl").open("w") as joined:
            for line in (out/"lifetime-samples.jsonl").read_text().splitlines():
                r=json.loads(line)
                repeats,ns=map(int,(out/"intervals"/f"{r['pid']}.tsv").read_text().split())
                assert repeats==r["repeats"] and 0<ns<=r["elapsed_ns"]
                r["lifetime_ns"]=r["elapsed_ns"];r["elapsed_ns"]=ns
                print(json.dumps(r),file=joined)
        for baseline in baselines:
            write_ratios(d,"region",baseline)
        for path in (d/"region-samples.jsonl", *d.glob("region*ratios.tsv")):
            (out/path.name).write_bytes(path.read_bytes())


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--cpu",type=int);ap.add_argument("--time-products",action="store_true")
    ap.add_argument("--cpp-words",action="store_true",help="compare word maps and sets with both Rust and C++")
    args=ap.parse_args();out=args.out.resolve()
    kinds = ("map_word", "set_word") if args.cpp_words else KINDS
    arms = {**ARMS, "cpp":0} if args.cpp_words else ARMS
    baselines = [arm for arm in arms if arm != "vive"]
    if not args.time_products:
        build(out,kinds,arms)
        controls(out,kinds,arms)
    if args.cpu is not None:
        (out/"intervals").mkdir()
        os.environ["VIVE_CLEAR_INTERVALS"]=str(out/"intervals")
        measure(out,args.cpu,list(product(kinds,SIZES,MODES,LAYOUTS)),lambda k,n,m:model(n,m)[0],175,
                modes=arms,seed=SEED,name="lifetime",per_arm_time=True)
        for baseline in baselines:
            write_ratios(out,"lifetime",baseline)
        grade(out,baselines)
