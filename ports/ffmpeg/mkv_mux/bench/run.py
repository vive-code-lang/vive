"""Qualify and measure the complete indexed recode, its FFmpeg-writer control and stock."""
import argparse
from datetime import datetime, timezone
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import resource
import subprocess
import sys
import time

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from recode.av.check import command
from recode.av.duration import info
from results.recode.av.bench import inspect

CASES = ("short", "medium", "large")
MODES = ("pipe", "file")
ARMS = ("stock", "control", "vive")
SEED = 20261026
BLOCKS = 24


def utc():
    return datetime.now(timezone.utc).isoformat()


def qualify(bins, inputs, work, env):
    work.mkdir()
    report = {}
    for case in CASES:
        for mode in MODES:
            reference = None
            for arm in ARMS:
                dest = work / f"{case}-{mode}-{arm}.mkv"
                argv = command(bins[arm], inputs / (case+"-input.mkv"), "-" if mode == "pipe" else dest)
                if mode == "pipe":
                    with dest.open("wb") as stream:
                        result = subprocess.run(argv, stdout=stream, stderr=subprocess.PIPE, env=env, check=True)
                else:
                    result = subprocess.run(argv, capture_output=True, env=env, check=True)
                assert not result.stderr, (case, mode, arm, result.stderr)
                facts, payloads = inspect(bins["stock"], dest)
                observed = (facts, payloads, info(dest))
                if arm == "stock":
                    reference = observed
                else:
                    assert observed == reference, (case, mode, arm)
                report[f"{case}/{mode}/{arm}"] = {"argv":list(map(str,argv)), "packets":len(facts["default"]),
                                                 "bytes":dest.stat().st_size, **observed[2]}
    return report


def measure(bins, inputs, work, env):
    rng = random.Random(SEED)
    keys = [(case, mode) for case in CASES for mode in MODES]
    orders = {}
    for key in keys:
        orders[key] = list(permutations(ARMS)) * (BLOCKS // 6)
        rng.shuffle(orders[key])
    journal = (work / "runs.jsonl").open("w", buffering=1)
    for block in range(BLOCKS+1):
        order = keys.copy()
        rng.shuffle(order)
        for case, mode in order:
            for position, arm in enumerate(orders[case,mode][block-1] if block else ARMS):
                dest = "-" if mode == "pipe" else work / f"{case}-{arm}.mkv"
                argv = command(bins[arm], inputs / (case+"-input.mkv"), dest)
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
                start_utc = utc()
                start = time.perf_counter_ns()
                result = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                        stderr=subprocess.PIPE, env=env)
                wall = time.perf_counter_ns() - start
                stop_utc = utc()
                after = resource.getrusage(resource.RUSAGE_CHILDREN)
                row = {"block":block, "case":case, "sink":mode, "arm":arm, "position":position+1,
                       "started_utc":start_utc, "finished_utc":stop_utc, "wall_ns":wall,
                       "user_ns":round((after.ru_utime-before.ru_utime)*1e9),
                       "system_ns":round((after.ru_stime-before.ru_stime)*1e9), "exit":result.returncode,
                       "stderr":result.stderr.decode(), "argv":list(map(str,argv))}
                journal.write(json.dumps(row)+"\n")
                assert result.returncode == 0 and not result.stderr, row
    journal.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in (*ARMS, "inputs", "work"):
        parser.add_argument("--"+name, required=True, type=Path)
    parser.add_argument("--cpus", required=True)
    parser.add_argument("--revision", required=True)
    args = parser.parse_args()
    os.sched_setaffinity(0, {int(cpu) for cpu in args.cpus.split(",")})
    bins = {arm:getattr(args,arm).resolve() for arm in ARMS}
    env = {k:v for k,v in os.environ.items() if not k.startswith(("VIVE_","ASAN_","UBSAN_"))}
    inputs, work = args.inputs.resolve(), args.work.resolve()
    work.mkdir()
    result = qualify(bins, inputs, work/"admission", env)
    (work/"admission.json").write_text(json.dumps(result,indent=2)+"\n")
    metadata = {"revision":args.revision, "seed":SEED, "blocks":BLOCKS,
                "affinity":sorted(os.sched_getaffinity(0)), "host":platform.platform(),
                "bins":{k:str(v) for k,v in bins.items()},
                "started_utc":utc(), "load_start":os.getloadavg()}
    measure(bins, inputs, work, env)
    metadata.update(finished_utc=utc(),load_end=os.getloadavg())
    (work/"metadata.json").write_text(json.dumps(metadata,indent=2)+"\n")
