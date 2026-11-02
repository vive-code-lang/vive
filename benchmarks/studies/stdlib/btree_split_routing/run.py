"""Time the original full tree lifecycles, grading every returned witness."""
import argparse
from collections import defaultdict, deque
import csv
import gzip
from importlib.util import module_from_spec, spec_from_file_location
import itertools
import json
import math
import os
from pathlib import Path
import platform
import random
from statistics import median, quantiles
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.stdlib.btree_split_routing.prepare import HERE, ROOT, PRIOR, MODES, LAYOUTS, ROLES, ISSUERS, SOURCES, build, options, product, stage
from benchmarks.studies.stdlib.child_clock import MASK, busy, observe
from benchmarks.studies.stdlib.btree_split_routing.shape import verify_split

TABLE = ROOT / "core/bench/btree-into/results/split-routing.tsv"


def original(args):
    with gzip.open(HERE / "originals.json.gz", "rt") as inp:
        data = json.load(inp)
    cases = [tuple(case) for case in data["protocol"]["cases"]]
    core = stage(args, PRIOR)
    sys.path[:0] = [str(core), str(core / "bench/btree-into")]
    digests = {}
    for family in ("btree-into", "ordered"):
        spec = spec_from_file_location(family, core / "bench" / family / "measure.py")
        module = module_from_spec(spec)
        spec.loader.exec_module(module)
        for i, (kind, n, mode) in enumerate(cases):
            if kind.endswith("_into") == (family == "btree-into"):
                digest = module.digest(kind, n, mode)
                if data["digests"][str(i)] != digest:
                    raise ValueError(f"original witness differs from the independent model for {kind,n,mode}")
                digests[(kind, n, mode)] = digest
    children = data["children"]
    for i, layout, role, phase, calls, elapsed, cpu, wall, ticks, digest in children:
        if digest != (digests[cases[i]] * calls & MASK):
            raise ValueError(f"original child witness differs for {cases[i]}")
    accepted = defaultdict(dict)
    for i, layout, block, first, attempt, admitted, ai, bi in data["pairs"]:
        pair = [children[ai], children[bi]]
        if [x[:4] for x in pair] != [[i, layout, first, "full"], [i, layout, 1-first, "full"]]:
            raise ValueError(f"original child order differs for {cases[i]}")
        if admitted != all(x[8] == 0 and x[6] / x[7] >= .98 for x in pair):
            raise ValueError(f"original admission differs for {cases[i]}")
        if admitted:
            key = (*cases[i], LAYOUTS[layout])
            if (block, first) in accepted[key]:
                raise ValueError(f"duplicate original pair for {key}")
            accepted[key][block, first] = {x[2]: x[5] / x[4] for x in pair}
    with TABLE.open() as table:
        rows = list(csv.DictReader(table, delimiter="\t"))
    for row in rows:
        key = (row["kind"], int(row["n"]), int(row["mode"]), row["layout"])
        cells = accepted[key]
        if set(cells) != set(itertools.product(range(3), range(2))):
            raise ValueError(f"original arm order was not balanced for {key}")
        values = list(cells.values())
        observed = [median(x[0] for x in values), median(x[1] for x in values),
                    *quantiles([x[1] / x[0] for x in values], n=4, method="inclusive")]
        expected = [float(row[k]) for k in ("prior_ns","median_ns","ratio_q25","ratio_median","ratio_q75")]
        if observed != expected:
            raise ValueError(f"original summary differs for {key}")
    return data, cases, digests, {"cells": len(rows), "pilots": sum(x[3]=="pilot" for x in children),
                                 "children": len(children), "attempts": len(data["pairs"]),
                                 "accepted_pairs": sum(len(v) for v in accepted.values())}


def sibling(cpu):
    values = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    for item in values.split(","):
        ends = list(map(int, item.split("-")))
        for other in range(ends[0], ends[-1]+1):
            if other != cpu:
                return other


def qualify(args, subjects, cases, gold):
    checked = []
    for role, layout in itertools.product(subjects, LAYOUTS):
        for kind, n, mode in cases:
            app = product(args, role, kind, layout)
            output = subprocess.check_output([app, str(n), str(mode), "1"], text=True)
            digest = int(output.split()[0])
            if digest != gold[kind, n, mode]:
                raise ValueError(f"{role}/{kind}/{layout} returned a different witness")
            checked.append([role, kind, n, mode, layout, digest])
    return checked


def clock(args, cases, roles, gold):
    candidate, *controls = roles
    pilots, counts, attempts = [], {}, []
    def child(role, case, layout, calls):
        return observe(args, product(args, role, case[0], layout), case[1:], calls, gold[case])
    for case in cases:
        if args.target_ms is None:
            counts[case] = args.calls
            continue
        calls = 4
        warm_ns = 50_000_000 if args.original_schedule else min(50, args.target_ms / 4) * 1e6
        for target_ns in (warm_ns, args.target_ms * 1e6):
            values = []
            for layout, role in itertools.product(LAYOUTS, roles):
                sample = child(role, case, layout, calls)
                pilots.append(dict(case=case, layout=layout, role=role, **sample))
                values.append(sample["region_ns"])
            calls = max(4 if target_ns == warm_ns else 1, math.ceil(target_ns * calls / min(values)))
        counts[case] = calls
    plans = [(case, layout, block, order) for case in cases for layout in LAYOUTS
             for block in range(args.blocks) for control in controls
             for order in ((control,candidate), (candidate,control))]
    random.Random(args.seed).shuffle(plans)
    queue, grouped = deque(plans), defaultdict(list)
    while queue:
        case, layout, block, order = queue.popleft()
        if args.original_schedule:
            ticks = busy(args.sibling)
            while True:
                time.sleep(.1)
                now = busy(args.sibling)
                if ticks == now:
                    break
                ticks = now
        samples = {role: child(role, case, layout, counts[case]) for role in order}
        accepted = all(s["cpu_wall"] >= args.min_cpu_wall and
                       (args.sibling is None or not s["sibling_ticks"]) for s in samples.values())
        control = next(role for role in order if role != candidate)
        attempts.append(dict(case=case, layout=layout, control=control, block=block, order=order,
                             accepted=accepted, subjects=samples))
        if accepted:
            grouped[case,layout,control].append((samples[candidate]["region_ns"]/counts[case],
                                                 samples[control]["region_ns"]/counts[case]))
        else:
            queue.append((case, layout, block, order))
    result = []
    for (case, layout, control), values in sorted(grouped.items()):
        ratios = [x / y for x, y in values]
        result.append(dict(case=case, layout=layout, control=control, pairs=len(values),
                           candidate_ns=median(x for x,y in values), control_ns=median(y for x,y in values),
                           q25=quantiles(ratios,n=4,method="inclusive")[0], paired_median=median(ratios),
                           q75=quantiles(ratios,n=4,method="inclusive")[2]))
    return dict(pilots=pilots, attempts=attempts, summary=result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--kind", choices=MODES, action="append")
    parser.add_argument("--size", type=int, choices=(4096,65536), action="append")
    parser.add_argument("--mode", type=int, action="append")
    parser.add_argument("--all", action="store_true", help="all 20 original workload/size cells in both placements")
    parser.add_argument("--calls", type=int, default=4)
    parser.add_argument("--blocks", type=int, default=1, help="accepted pairs for each arm order")
    parser.add_argument("--target-ms", type=float, help="calibrate one common batch per workload")
    parser.add_argument("--seed", type=int, default=1733634)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--min-cpu-wall", type=float, default=0)
    parser.add_argument("--original-schedule", action="store_true", help="original 320 ms calibration, six pairs and quiet admission")
    parser.add_argument("--regrade-only", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--check-split", action="store_true", help="check complete tree shapes and outputs for the promoted median and both neighbors")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.original_schedule:
        if args.comparison != "historical" or args.cpu is None:
            parser.error("the original schedule needs --comparison historical and a reserved --cpu")
        args.all, args.blocks, args.target_ms, args.min_cpu_wall, args.seed = True, 3, 320, .98, 1733634
    if args.calls < 1 or args.blocks < 1 or (args.target_ms is not None and args.target_ms <= 0):
        parser.error("counts, blocks and target duration must be positive")
    args.sibling = sibling(args.cpu) if args.cpu is not None else None
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    data, original_cases, gold, frozen = original(args)
    filters = any([args.kind, args.size, args.mode])
    cases = [c for c in original_cases if (args.kind is None or c[0] in args.kind) and
             (args.size is None or c[1] in args.size) and (args.mode is None or c[2] in args.mode)]
    if not (args.all or filters):
        cases = [("set_into",4096,0),("set_into",4096,3)]
    if not cases:
        parser.error("no original workload has the requested mode")
    roles = ROLES[args.comparison]
    result = dict(historical=frozen, historical_events=data["events"], comparison=args.comparison, roles=roles,
                  sources={role:SOURCES[role] for role in roles}, issuers={role:ISSUERS[role] for role in roles if role in ISSUERS},
                  host=platform.platform(), cpu=args.cpu, sibling=args.sibling, cases=cases, seed=args.seed,
                  blocks_per_arm_order=args.blocks, calls=args.calls, target_ms=args.target_ms,
                  minimum_cpu_wall=args.min_cpu_wall, original_schedule=args.original_schedule)
    if not args.regrade_only:
        for role, kind in itertools.product(roles, dict.fromkeys(c[0] for c in cases)):
            build(args, role, kind)
        result["checks"] = qualify(args, roles, cases, gold)
        if args.check_split:
            result["split_shapes"] = verify_split(args, roles)
        if not args.check_only:
            result.update(clock(args, cases, roles, gold))
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result,separators=(",",":")) + "\n")
    print(json.dumps({k:result[k] for k in ("historical","comparison","cases","summary") if k in result}))


if __name__ == "__main__":
    main()
