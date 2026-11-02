#!/usr/bin/env python3
"""Compare whole registered FFmpeg MACE decodes with wall time and Callgrind Ir."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
STUDY = json.loads((HERE/"study.json").read_text())


def load_decode(source):
    directory = source / "ports/ffmpeg/mace"
    sys.path.insert(0, str(directory))
    spec = importlib.util.spec_from_file_location("registered_mace_bench", directory/"bench.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.decode


def command(binary, movie):
    return [binary, "-nostdin", "-v", "error", "-bitexact", "-i", movie, "-map", "0:a:0",
            "-af", "aresample", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]


def qualify_products(args, receipt, work, fixtures, names):
    sample_root = args.samples or Path(receipt["samples"])
    history = json.loads((Path(receipt["source"])/"ports/ffmpeg/mace/qualification.json").read_text())
    original = history["product_bytes_per_name_and_transport"]
    verified, raw, movies = [], {}, {}
    for f in fixtures:
        case = f["case"]
        movie = sample_root/"qt-surge-suite"/f["file"]
        source = movie.read_bytes()
        assert len(source)==f["bytes"] and hashlib.sha256(source).hexdigest()==f["sha256"], case
        movies[case] = movie
        stock = args.products/"official/stock/ffmpeg"
        expected = subprocess.check_output(command(stock,movie))
        reference = args.products/"official/src-stock/tests/ref/fate"/("qt-"+case)
        fate = reference.read_text().strip()
        assert hashlib.md5(expected, usedforsecurity=False).hexdigest()==fate, case
        assert len(expected)==original[case+"-file.pcm"], case
        raw[case] = expected
        for name in names:
            for arm, binary in receipt["comparisons"][name].items():
                output = subprocess.check_output(command(args.products/binary,movie))
                assert output==expected, (name,arm,case)
        verified.append({"case":case,"movie_bytes":len(source),"pcm_bytes":len(expected),
                         "fate_pcm_md5":fate,"pcm_sha256":hashlib.sha256(expected).hexdigest()})
    acceptance = {}
    if args.full:
        port = Path(receipt["source"])/"ports/ffmpeg/mace"
        for sdk in [n for n in names if n in {"official","git"}]:
            out=work/("public-"+sdk)
            out.mkdir(parents=True,exist_ok=True)
            with (out/"check.log").open("wb") as log:
                subprocess.run([sys.executable,"-I",port/"check.py","--build",args.products/sdk,"--samples",sample_root,
                                "--out",out,"--cc",args.cc],stdout=log,stderr=subprocess.STDOUT,check=True)
            checks=json.loads((out/"results.json").read_text())
            acceptance[sdk]={arm:{"products":len(row["products"]), "fate":row["fate_results"],
                                  "external_mace_imports":row["external_mace_imports"],
                                  "mace_object_bytes":row["mace_object_bytes"]} for arm,row in checks["builds"].items()}
    return raw,movies,verified,acceptance


def profile_task(args, decode, work, expected, cpu, task):
    study, arm, case, binary, movie = task
    name=f"{study}-{arm}-{case}"
    values=[]
    for repeat in range(args.ir_repeats):
        output=work/f"{name}-{repeat+1}.callgrind"
        decode(["taskset","-c",str(cpu),args.valgrind,"--tool=callgrind","--cache-sim=no","--branch-sim=no",
                "--callgrind-out-file="+str(output), *command(binary,movie)], expected[case], work/(name+".err"))
        fields=dict(line.split(": ",1) for line in output.read_text().splitlines()
                    if line.startswith(("summary: ","events: ","totals: ")))
        summary,total=int(fields["summary"]),int(fields["totals"])
        assert fields["events"]=="Ir" and 0<summary<2**63 and 0<total<2**63,(output,fields)
        values.append({"summary_ir":summary,"totals_ir":total})
    return (study,arm,case),values


def execute(args, work):
    receipt=json.loads((args.products/"build.json").read_text())
    decode=load_decode(Path(receipt["source"]))
    names=args.study or list(receipt["comparisons"])
    if any(name not in receipt["comparisons"] for name in names):
        raise ValueError("The selected comparison is not prepared")
    fixtures=[f for f in STUDY["fixtures"] if not args.case or f["case"] in args.case]
    expected,movies,qualification,acceptance=qualify_products(args,receipt,work,fixtures,names)
    tasks=[(study,arm,case,args.products/binary,movie) for study in names
           for arm,binary in receipt["comparisons"][study].items() for case,movie in movies.items()]
    ir={}
    profile_cpus=[]
    if not args.wall_only and not args.check_only:
        cores = {}
        for cpu in sorted(os.sched_getaffinity(0)):
            topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
            cores.setdefault(topology.read_text().strip(), cpu)
        profile_cpus = list(cores.values())[:min(args.jobs,len(tasks))]
        def collect(slot):
            return [profile_task(args,decode,work,expected,profile_cpus[slot],t)
                    for t in tasks[slot::len(profile_cpus)]]
        with ThreadPoolExecutor(max_workers=len(profile_cpus)) as pool:
            for measured in pool.map(collect,range(len(profile_cpus))):
                ir.update(measured)
    samples=[]
    selected_cpu=None
    if not args.instructions_only and not args.check_only:
        allowed=os.sched_getaffinity(0)
        selected_cpu=args.cpu if args.cpu is not None else min(allowed)
        if selected_cpu not in allowed: raise ValueError("The selected timing CPU is outside this process's affinity")
        os.sched_setaffinity(0,{selected_cpu})
        for study,arm,case,binary,movie in tasks:
            decode(command(binary,movie),expected[case],work/f"{study}-{arm}-{case}.err")
        rng=random.Random(args.seed)
        for block in range(args.blocks):
            pairs=[(study,case) for study in names for case in movies]
            rng.shuffle(pairs)
            for study,case in pairs:
                products=receipt["comparisons"][study]
                previous,candidate=products
                order=[previous,candidate,candidate,previous] if block%2==0 else [candidate,previous,previous,candidate]
                timings=[decode(command(args.products/products[arm],movies[case]),expected[case],
                                work/f"{study}-{arm}-{case}.err") for arm in order]
                medians={arm:statistics.median(ns for selected,ns in zip(order,timings) if selected==arm) for arm in products}
                samples.append({"study":study,"case":case,"block":block,"order":order,"wall_ns":timings,
                                "candidate_over_previous":medians[candidate]/medians[previous]})
    rows=[]
    for study in names:
        previous,candidate=receipt["comparisons"][study]
        for case in movies:
            selected=[s for s in samples if s["study"]==study and s["case"]==case]
            guest={arm:ir.get((study,arm,case),[]) for arm in (previous,candidate)}
            metrics={"study":study,"case":case,"previous":previous,"candidate":candidate,"guest_instructions":guest}
            if selected:
                ratios=[s["candidate_over_previous"] for s in selected]
                metrics["paired_wall_q25_median_q75"]=statistics.quantiles(ratios,n=4,method="inclusive") if len(ratios)>1 else ratios*3
                metrics["median_wall_ms"]={arm:statistics.median(ns for s in selected for a,ns in zip(s["order"],s["wall_ns"])
                                                                if a==arm)/1e6 for arm in (previous,candidate)}
            if guest[previous]:
                metrics["candidate_over_previous_ir"]=(statistics.median(r["summary_ir"] for r in guest[candidate])/
                                                       statistics.median(r["summary_ir"] for r in guest[previous]))
            rows.append(metrics)
    return {"ffmpeg":receipt["ffmpeg"],"release":receipt["release"],"provider":receipt["provider"],
            "issuers":receipt["issuers"],"linkage":receipt["linkage"],"cc":receipt["cc"],
            "cpu_model":next(s.split(":",1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                             if s.startswith("model name")),"system":platform.platform(),"wall_cpu":selected_cpu,"instruction_cpus":profile_cpus,
            "valgrind":subprocess.check_output([args.valgrind,"--version"],text=True).strip() if ir else None,
            "blocks":args.blocks if samples else 0,"seed":args.seed,"whole_process_ir_repeats":args.ir_repeats if ir else 0,
            "clock":"Wall starts immediately before Popen and ends after receiving the complete stdout PCM and waiting for process exit. Each entire FFmpeg executable also runs under Callgrind with Ir only and its own single-CPU affinity. Complete PCM is verified outside each wall interval.",
            "qualification":qualification,"public_qualification":acceptance,"results":rows,
            "wall_processes":len(samples)*4,"instruction_processes":len(ir)*args.ir_repeats},samples


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--products",type=Path,default=Path(os.environ.get("VIVE_FFMPEG_MACE_PRODUCTS",
                                                                    REPO/".research-cache/benchmarks/mace/products")))
    p.add_argument("--samples",type=Path)
    p.add_argument("--study",action="append",choices=["official","git","unification"])
    p.add_argument("--case",action="append",choices=[x["case"] for x in STUDY["fixtures"]])
    p.add_argument("--full",action="store_true",help="all original public acceptance checks and 12 ABBA/BAAB wall blocks")
    p.add_argument("--check-only",action="store_true")
    clocks=p.add_mutually_exclusive_group()
    clocks.add_argument("--wall-only",action="store_true")
    clocks.add_argument("--instructions-only",action="store_true")
    p.add_argument("--blocks",type=int)
    p.add_argument("--ir-repeats",type=int,default=1)
    p.add_argument("--cpu",type=int)
    p.add_argument("--jobs",type=int,default=4,help="parallel whole-process instruction profiles")
    p.add_argument("--seed",type=int,default=20261027)
    p.add_argument("--valgrind",default="valgrind")
    p.add_argument("--cc",default="clang")
    p.add_argument("--report",type=Path)
    p.add_argument("--groups",type=Path)
    p.add_argument("--artifacts",type=Path,help="retain profiles, stderr and public qualification products")
    args=p.parse_args()
    args.blocks=args.blocks if args.blocks is not None else (12 if args.full else 4)
    if args.blocks<1 or args.ir_repeats<1 or args.jobs<1:p.error("Counts and jobs must be positive.")
    args.products=args.products.resolve()
    if not (args.products/"build.json").exists():p.error("Prepare the MACE products first or select --products.")
    start=time.monotonic()
    if args.artifacts:
        args.artifacts.mkdir(parents=True,exist_ok=True)
        report,groups=execute(args,args.artifacts.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-mace-") as scratch:
            report,groups=execute(args,Path(scratch))
    report["wall_seconds"]=round(time.monotonic()-start,3)
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True)
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    if args.groups:
        args.groups.parent.mkdir(parents=True,exist_ok=True)
        args.groups.write_text("".join(json.dumps(s,separators=(",",":"))+"\n" for s in groups))
    for r in report["results"]:
        wall=r.get("paired_wall_q25_median_q75")
        print(r["study"],r["case"],f"{wall[1]:.3f}x wall" if wall else "",f'{r["candidate_over_previous_ir"]:.3f}x Ir' if "candidate_over_previous_ir" in r else "")
    print(f"{report['wall_processes']} wall and {report['instruction_processes']} instruction processes in {report['wall_seconds']:.2f} s")


if __name__=="__main__":
    main()
