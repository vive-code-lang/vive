"""Run the original complete Vec/Heap/Deque lifecycle clocks and independent controls."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from statistics import median, quantiles
import json
import os
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import ROOT, history, product
from qualification import ownership, regrade
from benchmarks.studies.stdlib.child_clock import observe
from benchmarks.studies.stdlib.clock_admission import admitted_groups

QUICK = {
    "suffix": [("cut_word", 4), ("cut_owner", 3)],
    "fill": [("cut_word", 2), ("cut_owner", 4)],
    "eager": [("drain_word", 3), ("drain_owner", 6)],
    "deferred": [("drain_word", 2), ("drain_owner", 6)],
    "first": [("drain_word", 1), ("drain_owner", 5)],
    "extra": [("drain_word", 9), ("drain_owner", 10)],
    "shrink": [("seq_vector_word", 2), ("seq_heap_owner", 3), ("seq_deque_owner", 1)],
}
HELD = {"suffix": "vector-truncate/8f49-clock", "fill": "vector-truncate/db94-clock",
        "eager": "vector-drain/5d0-clock", "deferred": "vector-drain/strategies",
        "first": "vector-drain/strategies-first", "extra": "vector-drain/strategies-extra",
        "shrink": "sequence-shrink/sequence-locked-qualified"}


def selected(panel, name, full):
    cases = panel["protocol"]["cases"]
    if full:
        return list(range(len(cases)))
    picks = [(kind, 4096, mode, ("clock-first", "kernel-first")[i % 2])
             for i, (kind, mode) in enumerate(QUICK[name])]
    return [cases.index(list(case)) for case in picks]


def original_jobs(panel, inputs, blocks, divisor):
    rows, names = panel["children"], panel["role_order"]
    jobs = []
    for index, block, accepted, members in panel["groups"]:
        if accepted and index in inputs and (blocks is None or block < blocks):
            order = [(names[rows[n][1]], max(1, rows[n][4] // divisor)) for n in members]
            jobs.append((index, block, order))
    return jobs


def control_jobs(panel, original, blocks):
    source = next(iter(panel["roles"]))
    if "eager" in panel["roles"]:
        source = next(role for role in panel["roles"] if role not in ("eager", "rust"))
    roles = ("before", "after", "clang++", "rust")
    jobs = []
    for i, block, order in original:
        if block >= blocks:
            continue
        counts = dict(order)
        start = (i + block // 2) % len(roles)
        rotation = roles[start:] + roles[:start]
        if block % 2:
            rotation = rotation[::-1]
        jobs.append((i, block, [(role, counts["rust" if role == "rust" else source]) for role in rotation]))
    return jobs


def paths(args, doc, panel, jobs, cohort, supplied):
    cases = panel["protocol"]["cases"]
    programs = {}
    for index, _, order in jobs:
        kind, _, _, layout = cases[index]
        for role, _ in order:
            key = (kind, layout, role)
            if key in programs:
                continue
            held = args.held_programs / HELD[args.panel] / f"{kind}-{role}-{layout}" if args.held_programs else None
            if cohort == "historical" and held and held.is_file():
                programs[key] = (held, "retained original ELF")
                continue
            if cohort == "historical":
                edition = panel["roles"][role]
                provider = "rust" if role == "rust" else "historical"
            else:
                edition, provider = panel["roles"]["rust"], role
            folder = product(args.repo, args.cache, doc["editions"][edition], provider, kind, supplied)
            programs[key] = (folder / layout, "source-built " + provider)
    return programs


def run_jobs(args, panel, jobs, programs, raw, cohort):
    cases, digests = panel["protocol"]["cases"], panel["digests"]
    def measure(job):
        index, block, order = job
        kind, n, mode, layout = cases[index]
        children = []
        for role, calls in order:
            exe, origin = programs[kind, layout, role]
            child = observe(args, exe, (n, mode), calls, digests[index], process=True)
            child.update(role=role, program_origin=origin)
            children.append(child)
        return {"cohort": cohort, "case": cases[index], "block": block, "children": children}
    return admitted_groups(args, jobs, measure, raw)


def audits(args, doc, panel, inputs, supplied):
    rows = []
    original = {(r["kind"], int(r["n"]), int(r["mode"]), r["arm"]): r for r in panel["allocations"]}
    seen = set()
    for i in inputs:
        kind, n, mode, _ = panel["protocol"]["cases"][i]
        for role, edition in panel["roles"].items():
            key = kind, n, mode, role
            if key in seen:
                continue
            seen.add(key)
            profile = "rust" if role == "rust" else "historical"
            exe = product(args.repo, args.cache, doc["editions"][edition], profile, kind, supplied) / "audit"
            proc = subprocess.run([exe, str(n), str(mode), "1"], capture_output=True, text=True, check=True)
            value = int(proc.stdout.split()[0])
            counts = list(map(int, proc.stderr.split()))
            if value != panel["digests"][i] or sum(counts[:3]) != counts[3]:
                raise ValueError((key, value, counts))
            old = original.get(key)
            if old:
                saved = [int(old[f]) for f in ("malloc", "calloc", "initial_realloc", "frees", "resizes", "sixteen_byte")]
            else:
                saved = None
            rows.append({"kind": kind, "n": n, "mode": mode, "role": role, "digest": value,
                         "counts": counts, "archived_counts": saved})
    return rows


def summarize(rows):
    grouped = defaultdict(list)
    for group in rows:
        if group["accepted"]:
            grouped[tuple(group["case"])].append({s["role"]: s["region_ns"] / s["calls"] for s in group["children"]})
    summary = []
    for case, blocks in sorted(grouped.items()):
        roles = sorted(blocks[0])
        comparisons = [(role, "rust") for role in roles if role != "rust"]
        if "eager" in roles:
            comparisons.extend((role, "eager") for role in roles if role not in ("rust", "eager"))
        if "after" in roles:
            comparisons.extend((("after", "before"), ("after", "clang++"), ("before", "clang++")))
        for role, base in comparisons:
            ratios = [v[role] / v[base] for v in blocks]
            quartiles = quantiles(ratios, n=4, method="inclusive") if len(ratios) > 1 else ratios * 3
            summary.append({"case": case, "role": role, "relative_to": base, "groups": len(blocks),
                            "median_ns_per_call": median(v[role] for v in blocks),
                            "control_ns_per_call": median(v[base] for v in blocks), "ratio_quartiles": quartiles})
    return summary


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("panel", choices=QUICK)
    parser.add_argument("--archived", action="store_true", help="recompute every original group admission and printed ratio")
    parser.add_argument("--ownership-checks", action="store_true", help="run the original grant, release and checker refusal histories")
    parser.add_argument("--full", action="store_true", help="all original case/layouts and admitted orders at their recorded calls")
    parser.add_argument("--comparison", choices=("historical", "unification", "all"), default="all")
    parser.add_argument("--blocks", type=int, help="first N original blocks of each input")
    parser.add_argument("--batch-divisor", type=int, help="divide each recorded child repetition count")
    parser.add_argument("--cpu", type=int, default=os.environ.get("VIVE_LIFECYCLE_CPU"))
    parser.add_argument("--sibling", type=int, default=os.environ.get("VIVE_LIFECYCLE_SIBLING"))
    parser.add_argument("--min-cpu-wall", type=float, help="full original admission is 0.98, bounded admission is 0.90")
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_LIFECYCLE_CACHE", ROOT / ".research-cache/bench-vector-lifecycle-clocks"))
    parser.add_argument("--repo", type=Path, default=os.environ.get("VIVE_LIFECYCLE_REPO", ROOT))
    parser.add_argument("--issuers", type=Path, default=os.environ.get("VIVE_LIFECYCLE_ISSUERS"))
    parser.add_argument("--held-programs", type=Path, help="use surviving original ELFs alongside rebuilt missing roles")
    parser.add_argument("--audit", action="store_true", help="run the original allocation hooks separately from the clocks")
    parser.add_argument("--raw", type=Path, help="write every offered group's physical child records as JSONL")
    args = parser.parse_args()
    start = time.monotonic_ns()
    doc = history()
    panel = doc["panels"][args.panel]
    if args.archived:
        print(json.dumps({"study": args.panel, "original": regrade(panel)}, indent=2))
        return
    supplied = json.loads(args.issuers.read_text()) if args.issuers else {}
    if args.ownership_checks:
        print(json.dumps({"study": args.panel, "ownership": ownership(args, doc, panel, supplied)}, indent=2))
        return
    if args.cpu is None:
        args.cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {args.cpu})
    if args.sibling is None:
        spec = Path(f"/sys/devices/system/cpu/cpu{args.cpu}/topology/thread_siblings_list").read_text().strip()
        siblings = set()
        for part in spec.split(","):
            ends = list(map(int, part.split("-")))
            siblings.update(range(ends[0], ends[-1] + 1))
        args.sibling = next(iter(siblings - {args.cpu}), None)
    if args.min_cpu_wall is None:
        args.min_cpu_wall = 0.98 if args.full else 0.90
    divisor = args.batch_divisor or (1 if args.full else 16)
    blocks = args.blocks if args.full else (args.blocks or 2)
    inputs = selected(panel, args.panel, args.full)
    jobs = original_jobs(panel, set(inputs), blocks, divisor)
    raw = args.raw.open("w") if args.raw else None
    result = {}
    try:
        for cohort in ("historical", "unification"):
            if args.comparison not in ("all", cohort):
                continue
            planned = jobs if cohort == "historical" else control_jobs(panel, jobs, args.blocks or 2)
            programs = paths(args, doc, panel, planned, cohort, supplied)
            rows = run_jobs(args, panel, planned, programs, raw, cohort)
            accepted = [g for g in rows if g["accepted"]]
            children = [s for g in accepted for s in g["children"]]
            result[cohort] = {"offered_groups": len(rows), "accepted_groups": len(accepted),
                "physical_children": sum(len(g["children"]) for g in rows), "accepted_children": len(children),
                "maximum_accepted_sibling_ticks": max(s["sibling_ticks"] for s in children),
                "minimum_accepted_cpu_wall": min(s["cpu_wall"] for s in children),
                "median_ns_per_call": summarize(rows), "programs": sorted({(str(p), o) for p, o in programs.values()})}
    finally:
        if raw:
            raw.close()
    checked = audits(args, doc, panel, inputs, supplied) if args.audit else []
    print(json.dumps({"study": args.panel, "full": args.full, "source": panel["source"],
        "original_case_layouts": len(panel["protocol"]["cases"]), "executed_case_layouts": len(inputs),
        "cpu": args.cpu, "sibling": args.sibling, "min_cpu_wall": args.min_cpu_wall, "batch_divisor": divisor,
        "cohorts": result, "allocation_histories": checked, "complete_seconds": (time.monotonic_ns() - start) / 1e9},
        indent=2))


if __name__ == "__main__":
    main()
