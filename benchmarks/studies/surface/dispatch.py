#!/usr/bin/env python3
"""Replay the historical Surface dispatch command groups with Linux wait4 accounting."""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(HERE/"artifacts"))
from stage import DISPATCH_GROUP, EXPORT_CORE, PUBLIC_GROUP, stage
from run import check_export, ensure_binaries

ARCHIVE = ROOT/"docs/research/results/export-groups/dispatch-paired.json"
OBSERVER = ROOT/"surface/tests/libraries/borrowed-bytes/av1/costs/measurement.py"


def paired(groups):
    result = {}
    for family in ("plain","modules"):
        for calls in ("inline","shared"):
            matched = [g for g in groups if g["family"] == family and g["calls"] == calls]
            before = {g["iteration"]:g for g in matched if g["variant"] == "before"}
            after = {g["iteration"]:g for g in matched if g["variant"] == "after"}
            ratios = [after[i]["command_elapsed_sum"]/b["command_elapsed_sum"] for i,b in before.items()]
            emission = [after[i]["emission_seconds"]/b["emission_seconds"] for i,b in before.items()]
            result[family+"-"+calls] = {
                "before": statistics.median(g["command_elapsed_sum"] for g in before.values()),
                "after": statistics.median(g["command_elapsed_sum"] for g in after.values()),
                "paired_ratios": ratios, "median_paired_ratio": statistics.median(ratios),
                "after_faster_pairs": sum(r < 1 for r in ratios), "emission_ratios": emission,
                "median_emission_ratio": statistics.median(emission)}
    return result


def run(sources, work, iterations, clang):
    spec = spec_from_file_location("surface_command_accounting",OBSERVER)
    measurement = module_from_spec(spec)
    spec.loader.exec_module(measurement)
    historical = json.loads(ARCHIVE.read_text())
    rows = {r["label"]:r for r in historical["commands"]}
    variants = {"before":sources/PUBLIC_GROUP[:9], "after":sources/DISPATCH_GROUP[:9]}
    core = sources/EXPORT_CORE[:9]/"core"
    fixture = variants["before"]/"surface/tests/export-groups"
    prefixes = {**{"$RUNS/"+name+"/surface/vive": str(path/"surface/vive") for name,path in variants.items()},
                "$VIVE_ROOT/core": str(core), "$VIVE_ROOT/surface/tests/export-groups": str(fixture),
                "$RUNS":str(work), "clang-18":clang}

    def expand(value):
        for prefix, replacement in prefixes.items():
            if value == prefix or value.startswith(prefix+"/"):
                return replacement+value[len(prefix):]
        return value

    groups, commands = [], []
    references = {}
    for group in historical["groups"]:
        if group["iteration"] >= iterations:
            continue
        family,calls,variant = (group[x] for x in ("family","calls","variant"))
        names = group["commands"]
        emit = [expand(x) for x in rows[names[0]]["argv"]]
        product = Path(emit[emit.index("--output-dir")+1])
        product.parent.mkdir(parents=True,exist_ok=True)
        key = (family,calls)
        if key not in references:
            reference = work/("qualified-"+family+"-"+calls)
            seed = emit.copy()
            seed[0] = str(variants["before"]/"surface/vive")
            seed[seed.index("--output-dir")+1] = str(reference)
            subprocess.run(seed,check=True,stdout=subprocess.DEVNULL)
            references[key] = reference
        cohort = []
        started = time.perf_counter()
        for name in names:
            argv = [expand(x) for x in rows[name]["argv"]]
            usage, stdout, stderr = measurement.measured(argv,work/("clock-"+name),cwd=variants["before"])
            if usage["exit_code"]:
                raise RuntimeError(name+"\n"+stderr)
            cohort.append({"label":name,**usage})
            if name.endswith("-emit"):
                manifest = json.loads((product/"manifest.json").read_text())
                for entry in manifest["entries"]:
                    for member in (entry["core"],entry["source_map"]):
                        if (product/member).read_bytes() != (references[key]/member).read_bytes():
                            raise ValueError(f"dispatch changed {family}/{calls}/{member}")
            elif name.endswith("-export"):
                entry = name.rsplit("-",2)[1]
                (product/(entry+".c")).write_text(stdout)
        wall = time.perf_counter()-started
        commands.extend(cohort)
        vectors = json.loads((fixture/("cases.json" if family=="plain" else "modules/cases.json")).read_text())["cases"]
        verified = sum(check_export(product/(entry["entry"]+".so"),[v for v in vectors if v["entry"]==entry["entry"]])
                       for entry in manifest["entries"])
        groups.append({"iteration":group["iteration"],"family":family,"calls":calls,"variant":variant,
                       "commands":names,"group_wall_seconds":wall,
                       "command_elapsed_sum":sum(c["elapsed_seconds"] for c in cohort),
                       "emission_seconds":cohort[0]["elapsed_seconds"],
                       "user_seconds":sum(c["user_seconds"] for c in cohort),
                       "system_seconds":sum(c["system_seconds"] for c in cohort),
                       "peak_rss_kib":max(c["max_rss_kib"] for c in cohort),"qualified_inputs":verified})
    return {"revisions":{"before":PUBLIC_GROUP,"after":DISPATCH_GROUP,"core":EXPORT_CORE},
            "iterations":iterations,"cpu":sorted(os.sched_getaffinity(0)),"host":platform.machine(),
            "commands":commands,"groups":groups,"summary":paired(groups)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,help="reuse staged Surface artifact sources and Core tools")
    parser.add_argument("--out",type=Path,default=Path("surface-dispatch-resources.json"))
    parser.add_argument("--iterations",type=int,choices=range(1,10),default=2)
    parser.add_argument("--cpu",type=int)
    parser.add_argument("--clang",default="clang-18")
    parser.add_argument("--lake",default="lake")
    args=parser.parse_args()
    if platform.system()!="Linux":parser.error("the original wait4 RSS observer reports KiB on Linux")
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{cpu})
    with tempfile.TemporaryDirectory(prefix="vive-dispatch-groups-") as tmp:
        work=Path(tmp)
        sources=args.sources.resolve() if args.sources else work/"sources"
        if not args.sources:stage(ROOT,sources,["public-exports"])
        ensure_binaries(sources,"public-exports",args.lake)
        result=run(sources,work,args.iterations,shutil.which(args.clang) or args.clang)
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(result['commands'])} commands, {len(result['groups'])} groups, {sum(g['qualified_inputs'] for g in result['groups'])} native outputs")


if __name__=="__main__":
    main()
