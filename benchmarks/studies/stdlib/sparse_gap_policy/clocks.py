"""Grade and replay the original in-process CLOCK_MONOTONIC and thread CPU clocks."""
from collections import defaultdict, deque
from itertools import permutations, product
import math
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import time

from products import KINDS, LAYOUTS, MASK, digest
from benchmarks.studies.stdlib.child_clock import busy


def grade(subjects, groups, n, cases, roles, candidate, counts, target, block_count):
    by_pid = {s["pid"]: s for s in subjects}
    if len(by_pid) != len(subjects):
        raise ValueError("Repeated process identifier")
    pilots = defaultdict(list)
    admitted = defaultdict(dict)
    for row in subjects:
        key = "/".join(row[k] for k in ("case", "kind", "layout"))
        expected = digest(row["kind"], n, *cases[row["case"]]) * row["repeats"] & MASK
        quiet = row["sibling_ticks"] == 0 and row["thread_ns"] / row["wall_ns"] >= .98
        if row["digest"] != expected or row["admitted"] != quiet:
            raise ValueError((row["pid"], "digest or admission"))
        if row["stage"] == "pilot":
            pilots[key].append(row)
        elif row["repeats"] != counts[key]:
            raise ValueError((key, "calibrated calls"))
    for key, rows in pilots.items():
        if {r["arm"] for r in rows} != set(roles) or len(rows) != len(roles):
            raise ValueError((key, "pilot roles"))
        expected = math.ceil(target / min(r["thread_ns"] / r["repeats"] for r in rows))
        if counts[key] != expected:
            raise ValueError((key, "pilot calibration"))
    for group in groups:
        key = "/".join(group[k] for k in ("case", "kind", "layout"))
        rows = [by_pid[pid] for pid in group["pids"]]
        if ([r["arm"] for r in rows] != list(group["order"]) or
                any(r["group"] != group["group"] or r["stage"] != "full" or
                    "/".join(r[k] for k in ("case", "kind", "layout")) != key for r in rows) or
                all(r["admitted"] for r in rows) != group["accepted"]):
            raise ValueError((key, group["group"], "child correspondence"))
        if group["accepted"]:
            if group["group"] in admitted[key]:
                raise ValueError((key, group["group"], "repeated admitted group"))
            admitted[key][group["group"]] = {r["arm"]: r["wall_ns"] / r["repeats"] for r in rows}
    result = {}
    for key in counts:
        frames = list(admitted[key].values())
        if len(frames) != block_count:
            raise ValueError((key, len(frames), block_count))
        result[key] = {
            "groups": len(frames),
            "median_ns": {arm: median(f[arm] for f in frames) for arm in roles},
            "paired_" + candidate + "_over": {
                arm: median(f[candidate] / f[arm] for f in frames) for arm in roles if arm != candidate},
        }
    return result


def regrade(policy, capture):
    protocol = capture["protocol"]
    roles = ("base", policy, "cpp")
    cells = grade(capture["subjects"], capture["groups"], protocol["n"], protocol["cases"],
                  roles, policy, protocol["counts"], 25_000_000, 6)
    if cells != capture["summary"]:
        raise ValueError((policy, "archived cell summary"))
    return dict(cells=cells, children=len(capture["subjects"]),
                pilots=sum(r["stage"] == "pilot" for r in capture["subjects"]),
                attempts=len(capture["groups"]), accepted=sum(g["accepted"] for g in capture["groups"]))


def run_clock(args, policy, capture, programs, cohort):
    protocol = capture["protocol"]
    n, cases = protocol["n"], protocol["cases"]
    cells = list(product(cases, KINDS, LAYOUTS)) if args.full else [
        ("dense-wide", "words", "driver-first"),
        ("alternating-narrow", "words", "kernel-first"),
        ("sparse-narrow", "owners", "driver-first"),
    ]
    if args.focus:
        label, kind = args.focus.split("/")
        cells = [(label, kind, layout) for layout in LAYOUTS]
    historical = cohort == "historical"
    intervention = cohort == "intervention"
    candidate = policy if historical or intervention else "after"
    if historical:
        roles = ("base", policy, "cpp")
    elif intervention:
        roles = ("base", policy, "sized", "rust")
    else:
        roles = ("before", "after", "sized", "rust")
    target = 25_000_000 if args.full else 3_000_000
    orders = list(permutations(roles)) if historical and args.full else [
        roles[i:] + roles[:i] for i in range(len(roles))]
    if historical and args.full:
        selected = set(cells)
        schedule = [(*row[:4], tuple(row[4])) for row in protocol["schedule"] if tuple(row[:3]) in selected]
    else:
        schedule = [(*cell, block, order) for cell in cells for block, order in enumerate(orders)]
        random.Random(args.seed).shuffle(schedule)
    cpu = args.cpu
    raw = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    sibling, = {int(i) for i in raw.replace("-", ",").split(",")} - {cpu}
    samples, groups, counts = [], [], {}

    def observe(cell, role, repeats, block, phase):
        label, kind, layout = cell
        if historical or intervention:
            path = programs["historical" if historical else "after"] / role
        else:
            stage, implementation = (role, policy) if role in ("before", "after") else ("after", role)
            path = programs[stage] / implementation
        argv = [str(path / (kind + "-" + layout)), *map(str, (n, *cases[label], repeats))]
        tick = busy(sibling)
        start = time.time_ns()
        child = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        stdout, stderr = child.communicate()
        stop = time.time_ns()
        ticks = busy(sibling) - tick
        if child.returncode or stderr:
            raise RuntimeError((argv, child.returncode, stderr.decode()))
        value, elapsed, thread = map(int, stdout.split())
        if value != (digest(kind, n, *cases[label]) * repeats & MASK):
            raise ValueError((argv, value, "complete digest"))
        row = dict(case=label, kind=kind, layout=layout, arm=role, repeats=repeats, stage=phase,
                   group=block, pid=child.pid, wall_ns=elapsed, thread_ns=thread, digest=value,
                   sibling_ticks=ticks, admitted=ticks == 0 and thread / elapsed >= .98,
                   argv=argv, start_utc_ns=start, end_utc_ns=stop)
        samples.append(row)
        return row

    affinity = os.sched_getaffinity(0)
    os.sched_setaffinity(0, {cpu})
    try:
        for cell in cells:
            pilots = [observe(cell, role, 8, -1, "pilot") for role in roles]
            counts["/".join(cell)] = math.ceil(target / min(r["thread_ns"] / 8 for r in pilots))
        pending = deque(schedule)
        deadline = time.monotonic() + 900
        while pending and len(groups) < len(schedule) * 8 and time.monotonic() < deadline:
            label, kind, layout, block, order = pending.popleft()
            cell = (label, kind, layout)
            ticks = busy(sibling)
            time.sleep(.075 if args.full else .002)
            if busy(sibling) != ticks:
                pending.appendleft((*cell, block, order))
                continue
            rows = [observe(cell, role, counts["/".join(cell)], block, "full") for role in order]
            ok = all(r["admitted"] for r in rows)
            groups.append(dict(case=label, kind=kind, layout=layout, group=block, order=list(order),
                               accepted=ok, pids=[r["pid"] for r in rows]))
            if not ok:
                pending.append((*cell, block, order))
        if pending:
            raise RuntimeError((cohort, len(pending), "unfilled groups"))
    finally:
        os.sched_setaffinity(0, affinity)
    summary = grade(samples, groups, n, cases, roles, candidate, counts, target, len(orders))
    return dict(roles=roles, source=policy, n=n, worker=cpu, sibling=sibling,
                target_ns=target, counts=counts, summary=summary, groups=groups, subjects=samples)
