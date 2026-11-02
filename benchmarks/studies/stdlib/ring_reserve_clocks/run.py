"""Run the prepared exact and occupied-run deque reserve clocks."""
import argparse
from collections import defaultdict, deque
import csv
import gzip
import io
import itertools
import json
import math
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from products import HISTORICAL, KINDS, LAYOUTS, OBSERVER, OPS, ROOT, digest, programs
from benchmarks.studies.stdlib.child_clock import busy, observe
from benchmarks.studies.stdlib.ring_reserve_counts.run import owners

BOUNDED = {"word": [(4096, 2, "clock-first")], "owner": [(4096, 4, "clock-padded")]}
FULL = list(itertools.product((65536,), range(7), LAYOUTS))


def read_jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def paired_table(samples, groups, cases, candidate, pilot_calls, target_ns, blocks):
    children = {(s["pid"], s["start_utc_ns"]): s for s in samples}
    pilots, admitted = defaultdict(list), defaultdict(dict)
    for s in samples:
        other, n, op, layout = s["case"]
        value, ns = map(int, s["stdout"].split())
        if s["status"] or s["stderr"] or ns != s["elapsed_ns"] or ns <= 0 or value != digest(n, OPS[op]) * s["repeats"] % 2**64:
            raise ValueError((s["pid"], s["case"], "complete checked ring"))
        if s["phase"] == "pilot":
            pilots[tuple(s["case"])].append(s["wall_ns"])
    used = set()
    for group in groups:
        ids = [tuple(p) for p in group["processes"]]
        rows = [children[p] for p in ids]
        quiet = all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in rows)
        if (quiet != group["accepted"] or [r["arm"] for r in rows] != list(group["order"]) or
                any(r["case"] != group["case"] or r["block"] != group["block"] for r in rows)):
            raise ValueError((group["case"], group["block"], "paired children"))
        used.update(ids)
        if quiet:
            admitted[tuple(group["case"])][group["block"]] = rows
    if used != {key for key, row in children.items() if row["phase"] != "pilot"}:
        raise ValueError("Incomplete reserve child join")
    stream = io.StringIO()
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(("other", "n", "operation", "layout", "pairs", "calls_per_child", candidate + "_ns",
                     "other_ns", "q25", "paired_median", "q75"))
    for case in map(tuple, cases):
        other, n, op, layout = case
        calls = max(1, math.ceil(target_ns * pilot_calls / min(pilots[case])))
        if len(pilots[case]) != 2 or set(admitted[case]) != set(range(blocks)):
            raise ValueError((case, "incomplete reserve schedule"))
        observations = []
        for pair in admitted[case].values():
            if any(s["repeats"] != calls for s in pair):
                raise ValueError((case, "calibrated calls"))
            observations.append({s["arm"]: s["elapsed_ns"] / calls for s in pair})
        lo, mid, hi = statistics.quantiles([p[candidate] / p["other"] for p in observations], n=4, method="inclusive")
        writer.writerow((other, n, OPS[op], layout, len(observations), calls,
                         round(statistics.median(p[candidate] for p in observations)),
                         round(statistics.median(p["other"] for p in observations)), lo, mid, hi))
    return stream.getvalue()


def regrade(study):
    with gzip.open(HERE / "history.json.gz", "rt") as f:
        captures = json.load(f)[study]
    facts = {}
    for kind, q in captures.items():
        subjects, groups, monitor = q["subjects"], q["groups"], q["children"]
        keys = ("pid", "argv", "status", "affinity", "phase", "start_utc_ns", "end_utc_ns")
        if [tuple(s[k] for k in keys) for s in subjects] != [tuple(s[k] for k in keys) for s in monitor]:
            raise ValueError((kind, "retained PID journal"))
        proto = q["protocol"]
        table = paired_table(subjects, groups, proto["cases"], "checked", proto["pilot_calls"],
                             proto["target_child_wall_ns"], 8)
        if table != q["table"]:
            raise ValueError((kind, "original paired table"))
        facts[kind] = dict(cells=len(proto["cases"]), children=len(subjects), pilots=sum(s["phase"]=="pilot" for s in subjects),
                           attempts=len(groups), admitted=sum(g["accepted"] for g in groups),
                           journal_pids=len(monitor), seed=proto["seed"])
    return facts, captures


def functional(subjects, cases):
    frames = []
    for n, op, layout in cases:
        for role, paths in subjects.items():
            result, ns = map(int, subprocess.check_output([paths[layout], str(n), str(op), "1"], text=True).split())
            if result != digest(n, OPS[op]) or ns <= 0:
                raise ValueError((role, n, op, layout, result))
            frames.append([role, n, OPS[op], layout, result])
    return frames


def scored(args, subjects, cases, candidate, seed, target, blocks):
    samples, groups, counts = [], [], {}
    order = ((candidate, "other"), ("other", candidate)) * (blocks // 2)
    pilot_calls = 64
    def child(case, arm, calls, phase, block):
        other, n, op, layout = case
        role = other if arm == "other" else candidate
        r = observe(args, subjects[role][layout], (n, op), calls, digest(n, OPS[op]), process=True)
        s = dict(case=case, arm=arm, role=role, phase=phase, block=block, repeats=calls,
                 pid=r["pid"], argv=r["argv"], status=r["status"], affinity=r["affinity"],
                 start_utc_ns=r["start_utc_ns"], end_utc_ns=r["end_utc_ns"], wall_ns=r["child_wall_ns"],
                 cpu_wall=r["cpu_wall"], sibling_ticks=r["sibling_ticks"], elapsed_ns=r["region_ns"],
                 stdout=r["stdout"], stderr=r["stderr"])
        samples.append(s)
        return s
    for case in cases:
        pilot = [child(case, arm, pilot_calls, "pilot", None) for arm in order[0]]
        counts[tuple(case)] = max(1, math.ceil(target * pilot_calls / min(r["wall_ns"] for r in pilot)))
    queue = [(case, b, seq) for case in cases for b, seq in enumerate(order)]
    random.Random(seed).shuffle(queue)
    pending = deque(queue)
    while pending:
        tick = busy(args.sibling)
        time.sleep(.075)
        if busy(args.sibling) != tick:
            continue
        case, b, seq = pending.popleft()
        rows = [child(case, arm, counts[tuple(case)], "full", b) for arm in seq]
        accepted = all(s["cpu_wall"] >= .98 and s["sibling_ticks"] == 0 for s in rows)
        groups.append(dict(case=case, block=b, order=seq, accepted=accepted,
                           processes=[[s["pid"], s["start_utc_ns"]] for s in rows]))
        if not accepted:
            pending.append((case, b, seq))
    return dict(subjects=samples, groups=groups, paired=paired_table(samples, groups, cases, candidate, pilot_calls, target, blocks))


def original_full(phase, program, kind, subjects, capture, cpu):
    stage = phase / (kind + "-bindings")
    stage.mkdir()
    (stage / "subjects.json").write_text(json.dumps({r+"/"+l:str(path) for r,links in subjects.items() for l,path in links.items()}))
    (stage / "clock-config.json").write_text(json.dumps(capture["config"]))
    (stage / "bindings.json").write_text((program / "build.json").read_text())
    all_digests = json.loads((program / kind / "digests.json").read_text())
    gold = {str(mode): all_digests[f"65536/{mode}"] for mode in range(len(OPS))}
    (stage / "digests.json").write_text(json.dumps(gold))
    (phase / capture["config"]["stage"]).mkdir()
    subprocess.run(["taskset", "-c", str(cpu), sys.executable, "-I", "-S", "-B", OBSERVER, phase, str(cpu), stage], check=True)
    out = phase / capture["config"]["samples"]
    return dict(subjects=read_jsonl(out/"subjects.jsonl"), groups=read_jsonl(out/"groups.jsonl"),
                paired=(out/"paired.tsv").read_text(), protocol=json.loads((out/"protocol.json").read_text()))


def execute(args, work):
    original, captures = regrade(args.study)
    result = dict(study=args.study, original=original)
    if args.regrade:
        return result
    stages = [args.study] if "historical" in args.cohorts else []
    if "shipping" in args.cohorts:
        stages += ["before", "after"]
    product = {s:programs(args,s) for s in stages}
    result["products"] = {s:str(p) for s,p in product.items()}
    if args.prepare:
        return result
    cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    os.sched_setaffinity(0, {cpu})
    siblings = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    args.sibling, = {int(i) for i in siblings.replace("-", ",").split(",")} - {cpu}
    result.update(cpu=cpu, sibling=args.sibling, profile="full" if args.full else "bounded", cohorts={},
                  ownership={s:owners(path) for s,path in product.items()})
    target = (args.target_ms or (175 if args.full else 25)) * 1_000_000
    for cohort in args.cohorts:
        result["cohorts"][cohort] = {}
        for kind in KINDS:
            if cohort == "historical":
                candidate = "checked"
                roles = {r:(product[args.study],r) for r in HISTORICAL}
            else:
                candidate = "after"
                roles = {"after":(product["after"],"checked"),"before":(product["before"],"checked"),
                         "rust":(product["after"],"rust")}
            subjects = {r:{l:p/kind/worker/l for l in LAYOUTS} for r,(p,worker) in roles.items()}
            frames = FULL if args.full else BOUNDED[kind]
            data = dict(frames=functional(subjects, frames))
            if not args.check:
                cases = [(r,*f) for r in roles if r!=candidate for f in frames]
                seed = captures[kind]["config"]["seed"] if args.seed is None else args.seed
                if args.full and cohort=="historical" and target==175_000_000 and args.seed is None:
                    data.update(original_full(work,product[args.study],kind,subjects,captures[kind],cpu))
                else:
                    data.update(scored(args,subjects,cases,candidate,seed,target,8 if args.full else 2))
            result["cohorts"][cohort][kind] = data
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("study",choices=("exact","sparse"))
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--cache",type=Path,default=Path(tempfile.gettempdir())/"vive-ring-reserve-clocks")
    p.add_argument("--products",type=Path,help="directory containing the prepared stage products")
    for stage in ("exact","sparse","before","after"):
        p.add_argument("--"+stage+"-core",type=Path)
    p.add_argument("--lake",default="lake");p.add_argument("--cc",default="clang-18");p.add_argument("--rustc",default="rustc")
    p.add_argument("--cpu",type=int);p.add_argument("--target-ms",type=int);p.add_argument("--seed",type=int)
    p.add_argument("--cohorts",nargs="+",choices=("historical","shipping"),default=["historical","shipping"])
    p.add_argument("--full",action="store_true");p.add_argument("--check",action="store_true")
    p.add_argument("--prepare",action="store_true");p.add_argument("--regrade",action="store_true");p.add_argument("--out",type=Path)
    args=p.parse_args();args.cache=args.cache.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-ring-clock-") as tmp:
        result=execute(args,Path(tmp))
    data=json.dumps(result,separators=(",",":"))+"\n"
    if args.out:
        if args.out.suffix==".gz":
            with gzip.open(args.out,"wt") as f:f.write(data)
        else:args.out.write_text(data)
    else:print(data,end="")


if __name__=="__main__":
    main()
