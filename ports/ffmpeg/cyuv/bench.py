"""Compare both original FFmpeg program pairs after completing check.py on each."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import itertools
import json
import os
from pathlib import Path
import random
import re
import resource
import statistics
import subprocess
import time

from pixels import FILMS

PLAN = json.loads(Path(__file__).with_name("timing-plan.json").read_text())
ARMS = PLAN["arms"]


def utc():
    return datetime.now(timezone.utc).isoformat()


def siblings(cpu):
    fields = next(row.split()[1:9] for row in Path("/proc/stat").read_text().splitlines()
                  if row.startswith(f"cpu{cpu} "))
    ticks = list(map(int, fields))
    return ticks[3] + ticks[4], sum(ticks)


def delta(begin, end):
    return [end[0] - begin[0], end[1] - begin[1]]


def quiet(ticks):
    idle, total = ticks
    return total > 0 and 100 * idle >= 95 * total


def foreign(pair):
    full = len(os.sched_getaffinity(1))
    me = os.getpid()
    found = []
    for thread in Path("/proc").glob("[0-9]*/task/[0-9]*"):
        try:
            tid = int(thread.name)
            affinity = os.sched_getaffinity(tid)
        except OSError:
            continue
        if tid != me and len(affinity) < full and affinity & pair:
            found.append([tid, sorted(affinity)])
    return found


def participant(build, observed, role):
    ffmpeg = build / role / "ffmpeg"
    resident = observed / role / "resident"
    info = {}
    for kind, exe in (("ffmpeg", ffmpeg), ("resident", resident)):
        note = subprocess.check_output(["readelf", "-n", exe], text=True)
        info[kind] = {"path": str(exe), "bytes": exe.stat().st_size,
                      "build_id": re.search(r"Build ID: (\w+)", note)[1]}
    return info


def run_arm(actor, mode, codec, film, reference, data, golden, record, failed):
    if mode == "resident":
        command = [actor["resident"]["path"], film, reference, "8", "clock"]
    else:
        command = [actor["ffmpeg"]["path"], "-nostdin", "-threads", "1", "-v", "error", "-f", "avi",
                   "-i", film if mode == "file" else "pipe:0", "-map", "0:v:0", "-an", "-fps_mode",
                   "passthrough", "-threads", "1", "-c:v", "rawvideo", "-pix_fmt", "yuv411p",
                   "-f", "rawvideo", "pipe:1"]
    trials = record["trials"] = []
    record["argv"] = list(map(str, command))
    for _ in range(4):
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        started = time.monotonic_ns()
        proc = subprocess.Popen(command, stdin=subprocess.PIPE if mode == "pipe" else subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        wire, errors = proc.communicate(data if mode == "pipe" else None)
        wall = time.monotonic_ns() - started
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu = round(1e9 * (after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime))
        trial = {"pid": proc.pid, "status": proc.returncode, "wall": wall, "cpu": cpu, "stderr_bytes": len(errors)}
        trials.append(trial)
        try:
            assert proc.returncode == 0, (command, proc.returncode, errors[-800:])
            if mode == "resident":
                witness = json.loads(wire)
                frames = FILMS[codec][3]
                packets = frames + int(codec == "aura")
                assert [witness[k] for k in ("packets", "frames", "invalid", "bytes", "repeat")] == [
                    packets, frames, int(codec == "aura"), len(golden), 8]
                assert witness["elapsed_ns"] > 0
                trial.update(witness)
                trial["metric"] = witness["elapsed_ns"] / (8 * packets)
            else:
                assert wire == golden, (command, len(wire), len(golden))
                trial["metric"] = wall
        except (AssertionError, KeyError, ValueError):
            failed.mkdir(exist_ok=True)
            (failed / f"{proc.pid}.stdout").write_bytes(wire)
            (failed / f"{proc.pid}.stderr").write_bytes(errors)
            raise
    record.update({k: statistics.mean(t[k] for t in trials) for k in ("metric", "wall", "cpu")})


def summarize(rows):
    children = [t["pid"] for r in rows for arm in r["arms"].values() for t in arm["trials"]]
    assert len(children) == len(set(children))
    cells, refusals = {}, Counter()
    for codec, mode in itertools.product(PLAN["film_order"], PLAN["modes"]):
        name = codec + "/" + mode
        group = [row for row in rows if row["cell"] == name]
        kept = [row for row in group if row["accepted"]]
        assert len(kept) == 24 and {tuple(r["order"]) for r in kept} == set(itertools.permutations(ARMS))
        for row in group:
            if row["accepted"]:
                continue
            if row["foreign"] or "failure" in row:
                refusals["foreign_mask" if row["foreign"] else "program_failure"] += 1
                continue
            ticks = [*row["ticks"].values(), row["group_ticks"]]
            no_tick = any(total == 0 for _, total in ticks)
            busy = any(total > 0 and idle * 100 < 95 * total for idle, total in ticks)
            refusals["both" if no_tick and busy else "no_tick" if no_tick else "sibling_below95"] += 1
        medians = {a: {k: statistics.median(r["arms"][a][k] for r in kept) for k in ("metric", "cpu", "wall")}
                   for a in ARMS}
        paired = {}
        for origin in ("official", "git"):
            paired[origin] = {k: statistics.median(r["arms"][origin + "-vive"][k] /
                                                   r["arms"][origin + "-stock"][k] for r in kept)
                              for k in ("metric", "cpu", "wall")}
        cells[name] = {"accepted": len(kept), "attempts": len(group), "medians": medians, "vive_over_stock": paired}
    return {"accepted": sum(c["accepted"] for c in cells.values()), "attempts": len(rows),
            "children": len(children), "excluded": dict(refusals), "cells": cells}


def measure(args):
    assert os.sched_getaffinity(0) == {args.worker}
    args.out.mkdir(exist_ok=True)
    actors, gold_dirs = {}, []
    for origin in ("official", "git"):
        build = getattr(args, origin)
        observed = getattr(args, origin + "_observed")
        for role in ("stock", "vive"):
            actors[origin + "-" + role] = participant(build, observed, role)
            gold_dirs.append(observed / role / "films")
    site = {"worker": args.worker, "sibling": args.sibling, "nice": os.getpriority(os.PRIO_PROCESS, 0),
            "actors": actors, "samples": str(args.samples)}
    site_file = args.out / "site.json"
    if site_file.exists():
        assert json.loads(site_file.read_text()) == site
    else:
        site_file.write_text(json.dumps(site, indent=2) + "\n")
    rng = random.Random(PLAN["seed"])
    journal = args.out / "durations.jsonl"
    rows = [json.loads(line) for line in journal.read_text().splitlines()] if journal.exists() else []
    with journal.open("a", buffering=1) as out:
        for codec, mode in itertools.product(PLAN["film_order"], PLAN["modes"]):
            cell = codec + "/" + mode
            file = args.samples / FILMS[codec][0]
            data = file.read_bytes()
            relative = Path(codec + "-file", "decode.stdout")
            reference = gold_dirs[0] / relative
            golden = reference.read_bytes()
            assert all((g / relative).read_bytes() == golden for g in gold_dirs[1:])
            orders = list(itertools.permutations(ARMS))
            rng.shuffle(orders)
            for group, order in enumerate(orders):
                previous = [r for r in rows if r["cell"] == cell and r["group"] == group]
                if any(r["accepted"] for r in previous):
                    continue
                for attempt in range(len(previous) + 1, 101):
                    row = {"cell": cell, "group": group, "attempt": attempt, "order": list(order), "started": utc(),
                           "ticks": {}, "arms": {}, "foreign": [], "accepted": False}
                    begin = siblings(args.sibling)
                    try:
                        for arm in order:
                            row["foreign"].extend(foreign({args.worker, args.sibling}))
                            if row["foreign"]:
                                break
                            ticks = siblings(args.sibling)
                            record = row["arms"][arm] = {}
                            run_arm(actors[arm], mode, codec, file, reference, data, golden, record, args.out / "failures")
                            row["ticks"][arm] = delta(ticks, siblings(args.sibling))
                            row["foreign"].extend(foreign({args.worker, args.sibling}))
                            if row["foreign"]:
                                break
                        row["group_ticks"] = delta(begin, siblings(args.sibling))
                        row["accepted"] = (len(row["arms"]) == 4 and not row["foreign"] and
                                           all(quiet(t) for t in row["ticks"].values()) and quiet(row["group_ticks"]))
                    except Exception as exc:
                        row["failure"] = str(exc)
                        raise
                    finally:
                        if "group_ticks" not in row:
                            row["group_ticks"] = delta(begin, siblings(args.sibling))
                        row["finished"] = utc()
                        out.write(json.dumps(row) + "\n")
                        rows.append(row)
                    if row["foreign"]:
                        raise RuntimeError(row["foreign"])
                    if row["accepted"]:
                        break
                else:
                    raise RuntimeError((cell, group, "100 attempts exhausted"))
            print(cell, flush=True)
    (args.out / "summary.json").write_text(json.dumps(summarize(rows), indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("official", "git", "official-observed", "git-observed", "samples", "out"):
        parser.add_argument("--" + name, type=lambda value: Path(value).resolve(), required=True)
    for name in ("worker", "sibling"):
        parser.add_argument("--" + name, type=int, required=True)
    measure(parser.parse_args())
