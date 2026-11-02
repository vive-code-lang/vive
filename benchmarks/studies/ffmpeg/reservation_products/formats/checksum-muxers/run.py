#!/usr/bin/env python3
"""Measure the six actual FFmpeg checksum muxers and compare their complete wires."""
import argparse
from collections import Counter
from contextlib import contextmanager
import fcntl
import itertools
import json
import os
from pathlib import Path
import random
import resource
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import FORMATS, clock_cases, film, wires

MODES = ("resident", "file", "pipe")
COHORTS = {
    "historical": {"archive-stock":("archive","stock"), "archive-external":("archive","checked"),
                   "git-off":("git","stock"), "git-local":("git","checked")},
    "unification": {"archive-before":("archive","before"), "archive-after":("archive","after"),
                    "git-before":("git","before"), "git-after":("git","after")},
}
PAIRS = {"historical":(("archive-stock","archive-external"),("git-off","git-local")),
         "unification":(("archive-before","archive-after"),("git-before","git-after"))}


@contextmanager
def group_journal(path, configuration):
    """Resume accepted orders after a quiet-sibling or process interruption."""
    if path is None:
        yield [], lambda row: None
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a+b") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        stream.seek(0)
        data = stream.read()
        complete = data[:data.rfind(b"\n")+1]
        if len(data) != len(complete):
            stream.truncate(len(complete))
        records = [json.loads(line) for line in complete.splitlines()]

        def append(record):
            stream.write(json.dumps(record,separators=(",",":")).encode()+b"\n")
            stream.flush()

        if records:
            if records[0] != {"configuration":configuration}:
                raise ValueError(f"{path} belongs to a different clock or program. Select a fresh journal.")
        else:
            append({"configuration":configuration})
        yield records[1:], append


def ticks(cpu):
    line = next(s for s in Path("/proc/stat").read_text().splitlines() if s.startswith(f"cpu{cpu} "))
    fields = [int(v) for v in line.split()[1:9]]
    return fields[3]+fields[4], sum(fields)


def restricted_tasks(available, pair):
    hits = []
    for task in Path("/proc").glob("[0-9]*/task/[0-9]*"):
        tid = int(task.name)
        if tid == os.getpid():
            continue
        try:
            mask = os.sched_getaffinity(tid) & available
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
        if mask and mask != available and pair & mask:
            hits.append(tid)
    return hits


def executable(args, cohort, origin, role, mode):
    name = "resident" if mode=="resident" else "ffmpeg"
    if cohort=="historical" and args.original_products:
        archive_role = "vive" if role=="checked" else role
        return args.original_products/origin/("resident" if mode=="resident" else archive_role)/(archive_role if mode=="resident" else name)
    return args.cache/"historical/reservation-products/checksum-muxers"/origin/role/name


def observe(exe, fmt, mode, media, input_bytes, cases, gold, work, packet_repeats, cli_repeats):
    resident = mode=="resident"
    raw = work/"resident.wire"
    argv = [exe, media, fmt, str(packet_repeats), raw, "clock"] if resident else [
        exe, *(media if arg=="@film" else arg for arg in cases[fmt+"/"+mode]["argv"])]
    measurements = []
    for _ in range(1 if resident else cli_repeats):
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        begin = time.monotonic_ns()
        child = subprocess.Popen(argv, stdin=subprocess.PIPE if mode=="pipe" else subprocess.DEVNULL,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        stdout, stderr = child.communicate(input_bytes if mode=="pipe" else None)
        wall = time.monotonic_ns()-begin
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        if child.returncode:
            raise RuntimeError(f"{exe} {fmt}/{mode} returned {child.returncode}: {stderr.decode(errors='replace')}")
        sample = {"pid":child.pid, "process_wall_ns":wall,
                  "process_cpu_ns":round(((after.ru_utime-before.ru_utime)+(after.ru_stime-before.ru_stime))*1e9)}
        output = raw.read_bytes() if resident else stdout
        if output != gold:
            failure = Path(tempfile.mkdtemp(prefix="vive-checksum-wire-"))
            (failure/"actual.wire").write_bytes(output)
            (failure/"expected.wire").write_bytes(gold)
            raise ValueError(f"{exe} {fmt}/{mode} differs from the original complete wire. See {failure}")
        if resident:
            sample.update(json.loads(stdout))
            if sample["packets"]!=cases[fmt+"/resident"]["initial_packets"] or sample["repeats"]!=packet_repeats or sample["wire_bytes"]!=len(gold):
                raise ValueError(f"{fmt} reported a different resident boundary")
        measurements.append(sample)
    value = (measurements[0]["elapsed_ns"]/(measurements[0]["packets"]*packet_repeats) if resident
             else statistics.mean(x["process_wall_ns"] for x in measurements))
    return {"metric":value, "wire_bytes":len(gold), "processes":measurements}


def summarize(groups):
    cells = {}
    for (cohort, fmt, mode), rows in itertools.groupby(groups, key=lambda x:(x["cohort"],x["format"],x["mode"])):
        accepted = [x for x in rows if x["accepted"]]
        pairs = {}
        for ref, candidate in PAIRS[cohort]:
            ratios = [x["arms"][candidate]["metric"]/x["arms"][ref]["metric"] for x in accepted]
            pairs[candidate+"/"+ref] = {"reference_ns":statistics.median(x["arms"][ref]["metric"] for x in accepted),
                                        "candidate_ns":statistics.median(x["arms"][candidate]["metric"] for x in accepted),
                                        "median_ratio":statistics.median(ratios),
                                        "quartiles":statistics.quantiles(ratios, n=4, method="inclusive")[::2] if len(ratios)>1 else []}
        cells["/".join((cohort,fmt,mode))] = {"groups":len(accepted), "unit":"ns per input AVPacket" if mode=="resident" else "ns per complete FFmpeg command", "pairs":pairs}
    return cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("format", choices=(*FORMATS,"all"))
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE", HERE.parents[5]/".research-cache/ffmpeg"))
    parser.add_argument("--film", type=Path)
    parser.add_argument("--original-products", type=Path, help="an extracted original four-program material directory")
    parser.add_argument("--cohort", choices=("historical","unification","all"))
    parser.add_argument("--mode", choices=MODES, action="append")
    parser.add_argument("--original", action="store_true", help="use all 24 four-arm orders, 16 resident passes and four CLI children per arm")
    parser.add_argument("--blocks", type=int, choices=range(1,25))
    parser.add_argument("--seed", type=int, default=8116)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int, help="require the physical sibling to be at least 95 percent idle")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--journal", type=Path, help="save attempts and resume accepted orders with the same programs and clock")
    args = parser.parse_args()
    available = os.sched_getaffinity(0) if args.cpu is not None else set()
    if args.sibling is not None and not {args.cpu,args.sibling} <= available:
        parser.error("--cpu and --sibling must both belong to the worker's available cpuset")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.sibling is not None:
        os.nice(19-os.getpriority(os.PRIO_PROCESS,0))
    cohort = args.cohort or ("historical" if args.original_products else "all")
    cohorts = tuple(COHORTS) if cohort=="all" else (cohort,)
    formats = FORMATS if args.format=="all" else (args.format,)
    modes = args.mode or MODES
    blocks = args.blocks or (24 if args.original else 1)
    media = film(args.cache, args.film or (args.original_products/"samples/tscc/oneminute.avi" if args.original_products else None))
    data, cases, expected = media.read_bytes(), clock_cases(), wires()
    programs = {name:{arm:str(executable(args,name,origin,role,"file").resolve()) for arm,(origin,role) in COHORTS[name].items()}
                for name in cohorts}
    configuration = {"seed":args.seed,"blocks":blocks,"original":args.original,"cpu":args.cpu,"sibling":args.sibling,
                     "host":os.uname().nodename,"film":str(media.resolve()),"formats":list(formats),"modes":list(modes),"programs":programs}
    with tempfile.TemporaryDirectory(prefix="vive-checksum-clock-") as scratch, group_journal(args.journal,configuration) as (groups,append):
        def key_for(row):
            return row["cohort"],row["format"],row["mode"],row["block"]
        attempts = Counter(key_for(row) for row in groups)
        finished = {key_for(row) for row in groups if row["accepted"]}
        for name in cohorts:
            arms = COHORTS[name]
            rng = random.Random(args.seed)
            for fmt, mode in itertools.product(formats,modes):
                orders = list(itertools.permutations(arms))
                rng.shuffle(orders)
                for block, order in enumerate(orders[:blocks]):
                    key = (name,fmt,mode,block)
                    if key in finished:
                        continue
                    previous = attempts[key]
                    for attempt in range(100):
                        strict = args.sibling is not None
                        if strict and restricted_tasks(available, {args.cpu,args.sibling}):
                            raise RuntimeError("another restricted task is on the selected physical pair")
                        row = {"cohort":name,"format":fmt,"mode":mode,"block":block,"attempt":previous+attempt,"order":order,"arms":{}}
                        idle = {}
                        group_start = ticks(args.sibling) if strict else None
                        for arm in order:
                            origin, role = arms[arm]
                            before = ticks(args.sibling) if strict else None
                            row["arms"][arm] = observe(executable(args,name,origin,role,mode),fmt,mode,media,data,cases,expected[fmt+"-"+mode],
                                                       Path(scratch),16 if args.original else 1,4 if args.original else 1)
                            if strict:
                                after = ticks(args.sibling)
                                idle[arm] = [after[0]-before[0],after[1]-before[1]]
                                if restricted_tasks(available, {args.cpu,args.sibling}):
                                    raise RuntimeError("a new restricted task reached the selected physical pair")
                        row["sibling_ticks"] = idle
                        if strict:
                            group_end = ticks(args.sibling)
                            idle["group"] = [group_end[0]-group_start[0],group_end[1]-group_start[1]]
                        row["accepted"] = all(total>0 and rest>=.95*total for rest,total in idle.values())
                        groups.append(row)
                        append(row)
                        if row["accepted"]:
                            break
                    else:
                        raise RuntimeError(f"no eligible four-arm group for {name} {fmt}/{mode}")
    result = {"seed":args.seed,"cpu":args.cpu,"sibling":args.sibling,"blocks":blocks,"original_repeats":args.original,
              "accepted":sum(x["accepted"] for x in groups),"attempts":len(groups),
              "processes":sum(len(v["processes"]) for x in groups for v in x["arms"].values()),
              "cells":summarize(groups),"groups":groups}
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result, separators=(",",":"))+"\n")
    print(f"{result['accepted']} accepted four-arm groups, {result['processes']} verified FFmpeg processes")
    for cell, values in result["cells"].items():
        print(cell, values["unit"], " ".join(f"{key}={p['median_ratio']:.3f}" for key,p in values["pairs"].items()))


if __name__ == "__main__":
    main()
