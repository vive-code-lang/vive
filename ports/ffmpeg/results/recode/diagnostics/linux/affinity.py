"""Replay the Linux taskset experiment or summarize its saved observations."""
import argparse
import csv
import itertools
import json
from pathlib import Path
import random
import resource
import statistics
import subprocess
import sys
import time

PORT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(PORT))
from results.recode.bench import command

SEED = 20261030
CASES = ("medium", "large")
ARMS = tuple(itertools.product(("stock", "vive"), ("one", "two")))
COLUMNS = ("block","case","position","arm","affinity","wall_ns","user_ns","system_ns")


def schedule():
    rng = random.Random(SEED)
    orders = {case:rng.sample(list(itertools.permutations(ARMS)),24) for case in CASES}
    for block in range(24):
        cases = list(CASES)
        rng.shuffle(cases)
        for case in cases:
            for position, (arm, aff) in enumerate(orders[case][block],1):
                yield block+1,case,position,arm,aff


def measure(args, native_command, masks):
    def run(case, arm, affinity):
        native = native_command(case, arm)
        start = resource.getrusage(resource.RUSAGE_CHILDREN)
        tick = time.perf_counter_ns()
        child = subprocess.run(["taskset", "-c", masks[affinity], *map(str,native)], stdin=subprocess.DEVNULL,
                               stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        wall = time.perf_counter_ns()-tick
        end = resource.getrusage(resource.RUSAGE_CHILDREN)
        if child.returncode:
            raise RuntimeError(child.stderr.decode(errors="replace"))
        return wall, round((end.ru_utime-start.ru_utime)*1e9), round((end.ru_stime-start.ru_stime)*1e9)
    for case in CASES:
        for arm,aff in ARMS:
            run(case,arm,aff)
    with args.output.open("w", newline="", buffering=1) as f:
        writer = csv.writer(f,delimiter="\t")
        writer.writerow(COLUMNS)
        for block,case,pos,arm,aff in schedule():
            writer.writerow([block,case,pos,arm,aff,*run(case,arm,aff)])


def role_sample(args, native_command, masks):
    runs=[]
    for arm in ("stock", "vive"):
        for _ in range(3):
            argv=["taskset","-c",masks["two"],*map(str,native_command("large",arm))]
            with subprocess.Popen(argv,stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,
                                  stderr=subprocess.PIPE) as p:
                snaps=[]
                while p.poll() is None:
                    tasks=[]
                    for path in Path(f"/proc/{p.pid}/task").glob("*/stat"):
                        try:
                            value=path.read_text()
                        except (FileNotFoundError, ProcessLookupError):
                            continue
                        right=value.rfind(")")
                        fields=value[right+2:].split()
                        tasks.append(dict(tid=int(path.parent.name),name=value[value.index("(")+1:right],
                            utime_ticks=int(fields[11]),stime_ticks=int(fields[12]),processor=int(fields[36])))
                    snaps.append(tasks)
                    time.sleep(.002)
                err=p.communicate()[1].decode()
                if p.returncode: raise RuntimeError(err)
                runs.append(dict(arm=arm,argv=argv,exit=p.returncode,stderr=err,snapshots=snaps))
    args.output.write_text(json.dumps(runs,indent=2)+"\n")


def distribution(xs):
    q25,median,q75=statistics.quantiles(xs,n=4,method="inclusive")
    return {"median":median,"q25":q25,"q75":q75}


def summarize(rows):
    assert [(int(r["block"]),r["case"],int(r["position"]),r["arm"],r["affinity"]) for r in rows] == list(schedule())
    cells={(r["case"],int(r["block"]),r["arm"],r["affinity"]):
           (int(r["wall_ns"]),(int(r["user_ns"])+int(r["system_ns"]))) for r in rows}
    result={}
    for case in CASES:
        case_result={}
        for affinity in ("one","two"):
            group={}
            for index,metric in enumerate(("wall","cpu")):
                values={arm:[cells[case,b,arm,affinity][index] for b in range(1,25)] for arm in ("stock","vive")}
                ratios=[v/s for v,s in zip(values["vive"],values["stock"])]
                group[metric]={**{arm+"_ms":distribution([x/1e6 for x in vals]) for arm,vals in values.items()},
                               "paired_vive_stock":distribution(ratios),"vive_faster_blocks":sum(r<1 for r in ratios)}
            for arm in ("stock","vive"):
                group[arm+"_cpu_over_wall"]=distribution([cells[case,b,arm,affinity][1]/cells[case,b,arm,affinity][0]
                                                         for b in range(1,25)])
            case_result[affinity]=group
        case_result["paired_two_one_wall"]={arm:distribution([cells[case,b,arm,"two"][0]/cells[case,b,arm,"one"][0]
                                     for b in range(1,25)]) for arm in ("stock","vive")}
        result[case]=case_result
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="mode",required=True)
    for mode in ("measure","roles"):
        s=sub.add_parser(mode)
        s.add_argument("--stock",type=Path,required=True)
        s.add_argument("--public",type=Path,required=True)
        s.add_argument("--fixtures",type=Path,required=True)
        s.add_argument("--one-cpu",type=int,required=True)
        s.add_argument("--second-cpu",type=int,required=True)
        s.add_argument("--output",type=Path,required=True)
    summary=sub.add_parser("summary")
    summary.add_argument("rows",type=Path)
    args=parser.parse_args()
    if args.mode=="summary":
        with args.rows.open(newline="") as f:
            print(json.dumps(summarize(list(csv.DictReader(f,delimiter="\t"))),indent=2))
        return
    binaries={"stock":args.stock,"vive":args.public}
    affinity={"one":str(args.one_cpu),"two":f"{args.one_cpu},{args.second_cpu}"}
    def native_command(case, arm):
        return command(binaries[arm], args.fixtures/(case+".mkv"))
    if args.mode=="roles":
        role_sample(args,native_command,affinity)
    else:
        measure(args,native_command,affinity)


if __name__=="__main__":
    main()
