"""Original planner/node study replays and independently recomputed archived observations."""
from collections import defaultdict
import csv
import os
from pathlib import Path
import runpy
import statistics
import sys
from .common import ROOT,PORT,load,run

PLAN=ROOT/"core/bench/defradb-ordering/results/direct-host-linux"
NODE=PORT/"bench/query_policy"


def summarize_plans(timings):
    cells=defaultdict(list)
    for row in timings:
        if row["iterations"]<1 or row["elapsed_ns"]<=0: raise ValueError("invalid planner observation")
        key=(row["implementation"],row["workload"],row["mode"])
        cells[key].append(row["elapsed_ns"]/row["iterations"])
    return [{"arm":arm,"workload":work,"mode":mode,"samples":len(values),"median_ns_per_plan":statistics.median(values)}
            for (arm,work,mode),values in sorted(cells.items())]


def plans(out,args):
    first=args.phase=="first"
    if args.planner_products:
        if not hasattr(os,"sched_getaffinity"):raise SystemExit("the original planner product matrix needs Linux CPU affinity")
        cpu=args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
        path=out/"planner.json"
        script=PLAN/("run_planner_first_selected.py" if first else "run_planner_matrix.py")
        extra=[] if first else ["--iterations",str(args.calls)]
        run(sys.executable,script,"--binaries",args.planner_products,"--output",path,
            "--repeats",str(args.samples),"--cpu",str(cpu),*extra)
        label="live saved release planner products"
    else:
        path=PLAN/("planner-inline-extended-first-results.json" if first else "planner-inline-final61-results.json")
        label="archived original process observations, reaggregated"
    measured=load(path)
    return {"source":label,"rust_revision":measured["rust_revision"],"observations":len(measured["timings"]),
            "cells":summarize_plans(measured["timings"]), "scope":measured["scope"]}


def node(out,args):
    if not args.node_manifest:
        with (NODE/"link-results/absolute.tsv").open() as f: absolute=list(csv.DictReader(f,delimiter="\t"))
        with (NODE/"link-results/paired.tsv").open() as f: paired=list(csv.DictReader(f,delimiter="\t"))
        if len({r["case"] for r in absolute})!=12: raise ValueError("incomplete archived node table")
        return {"source":"archived node absolute and paired tables", "absolute_rows":len(absolute),
                "paired_rows":len(paired),"observations":absolute,
                "scope":"Published per-case node lifecycle CPU/wall summaries. Individual process times and allocation audits require the original data or built products."}
    original=runpy.run_path(str(NODE/"run.py")); products=original["load_binaries"](args.node_manifest)
    rows=[]
    for case in ("single_row","offset_page","indexed_page"):
        for phase in ("fresh","initialized"):
            reference=None
            for arm in ("original","scalar","native"):
                product=products[arm]
                assert case in original["cases"](product["node"]["path"])
                for profile in ("node","audit"):
                    row=original["invoke"](product[profile]["path"],case,phase,args.calls,
                        out/f"{arm}-{case}-{phase}-{profile}",args.cpu)
                    observation=(row["digest"],row["rows_total"],row["next_calls_last"])
                    if reference is None:reference=observation
                    assert reference==observation
                    rows.append({"arm":arm,"profile":profile,**row})
    return {"source":"live original node and allocation-audit binaries","observations":rows,
            "scope":"The registered Rust node/child lifecycle runs on three selected original fixtures in both phases. The audit product counts global allocation separately. No database store is opened."}
