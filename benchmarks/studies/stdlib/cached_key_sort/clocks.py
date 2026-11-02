"""Regrade original child clocks and run the same initialized suffix in balanced pairs."""
from collections import defaultdict, deque
from itertools import product
from math import ceil
from pathlib import Path
import random
from statistics import median, quantiles
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from child_clock import busy, observe

TREATMENTS = {"adaptive": ("adaptive", {"word":"radix", "generic":"generic"}),
              "public-radix": ("radix", {"generic":"generic"}),
              "clang": ("indirect", {"clang":"cpp"}), "rust": ("indirect", {"rust":"rust"}),
              "dense": ("dense", {"indirect":"indirect"}), "radix": ("radix", {"generic":"indirect"})}
MASK = 2**64-1


def admitted(rows):
    return all(row["cpu_wall"] >= .98 and row["sibling_ticks"] == 0 for row in rows)


def historical_order(cases, candidate, blocks, seed):
    orders = ((candidate, "other"), ("other", candidate))
    jobs = [(cell, block, orders[block % 2]) for cell in cases for block in range(blocks)]
    random.Random(seed).shuffle(jobs)
    return deque(jobs)


def pair_summary(pairs, candidate):
    ratios = [a[candidate] / a["other"] for a in pairs]
    q25, center, q75 = quantiles(ratios, n=4, method="inclusive")
    return [round(median(a[candidate] for a in pairs)), round(median(a["other"] for a in pairs)), q25, center, q75]


def regrade(original):
    cfg, table = original["config"], original["table"]
    cells = [(other, n, mode, layout) for other, mode, layout in product(cfg["baselines"], range(7), cfg["layouts"])
             for n in [cfg["case_sizes"][mode]]]
    if "children" not in original:
        expected = [(other, str(n), cfg["labels"][mode], layout) for other,n,mode,layout in cells]
        actual = [tuple(row[k] for k in ("other","n","operation","layout")) for row in table]
        if expected != actual or sum(int(row["pairs"]) for row in table) != original["qualification"]["admitted"]:
            raise ValueError("retained same-issuer paired table disagrees with its original cohort summary")
        return {"rows":len(table), "child_tape":False, **original["qualification"]}
    raw = original["children"]
    queue = historical_order(cells, cfg["candidate"], 8, cfg["seed"])
    by_cell = defaultdict(dict)
    used = set()
    for row in raw:
        gold = original["digests"][str(row["case"][2])]
        checksum, ns = map(int, row["stdout"].split())
        if (row["status"] or row["stderr"] or len(row["affinity"]) != 1 or
                checksum != gold * row["repeats"] & MASK or ns != row["elapsed_ns"] or ns <= 0):
            raise ValueError("retained process failed its original output and affinity checks")
    for group in original["groups"]:
        case, block, order = queue.popleft()
        if (case, block, order) != (tuple(group["case"]),group["block"],tuple(group["order"])):
            raise ValueError("original shuffled pair order differs")
        rows = [raw[i] for i in group["children"]]
        used.update(group["children"])
        if admitted(rows) != group["accepted"]:
            raise ValueError("original paired admission differs")
        if not group["accepted"]:
            queue.append((case, block, order))
            continue
        if any(tuple(row["case"]) != case or row["block"] != block or row["arm"] != arm
               for row, arm in zip(rows,order,strict=True)):
            raise ValueError("retained child labels differ")
        by_cell[case][block] = {row["arm"]:row["elapsed_ns"]/row["repeats"] for row in rows}
    if queue or used != {i for i,row in enumerate(raw) if row["phase"] == "full"}:
        raise ValueError("incomplete original clock schedule")
    candidate = cfg["candidate"]
    pilots = defaultdict(list)
    for row in raw:
        if row["phase"] == "pilot":
            pilots[tuple(row["case"])].append(row)
    floor = cfg["min_pilot_service_ns"]
    for case, saved in zip(cells,table,strict=True):
        counts = 64
        samples = pilots[case]
        for index in range(0,len(samples),2):
            left,right = samples[index:index+2]
            if [left["arm"],right["arm"]] != [candidate,"other"] or left["repeats"] != counts or right["repeats"] != counts:
                raise ValueError((case,"original pilot order or call count differs"))
            service = min(left["cpu_ns"],right["cpu_ns"])
            if service < floor:
                counts = min(counts*16,max(counts*2,ceil(counts*floor/service)))
            elif index+2 != len(samples) or ceil(175_000_000*counts/service) != int(saved["calls_per_child"]):
                raise ValueError((case,"original calibrated child count differs"))
        pairs = by_cell[case]
        values = pair_summary(list(pairs.values()),candidate)
        original_values = [float(saved[k]) for k in (candidate+"_ns","other_ns","q25","paired_median","q75")]
        if len(pairs) != int(saved["pairs"]) or values != original_values:
            raise ValueError((case,"retained paired statistics differ",values,original_values))
    return {"rows":len(table), "child_tape":True, **original["qualification"]}


def quiet_sibling(sibling, original):
    if original:
        last = busy(sibling)
        while True:
            time.sleep(.075)
            now = busy(sibling)
            if now == last:
                return
            last = now


def pair_clock(args, original, products, historical_roles):
    cfg = original["config"]
    full = args.profile == "original"
    modes = range(7) if full else (6,)
    cases = [(other,cfg["case_sizes"][mode],mode,layout) for other,mode,layout in product(cfg["baselines"],modes,cfg["layouts"])]
    candidate = cfg["candidate"]
    queue = historical_order(cases, candidate, 8 if full else 2, cfg["seed"])
    rows, groups, calibrated, accepted = [], [], {}, defaultdict(list)

    def child(case, arm, calls, phase, block):
        other, _, mode, layout = case
        source = historical_roles[candidate if arm == candidate else other]
        exe = products[source]["entries"][layout]["executable"]
        row = observe(args, exe, cfg["case_args"][mode], calls, original["digests"][str(mode)])
        row.update(case=case, arm=arm, role=source, phase=phase, block=block)
        rows.append(row)
        return row

    target = 175_000_000 if full else 25_000_000
    floor = cfg.get("min_pilot_service_ns",0) if full else 6_000_000
    for case in cases:
        calls = 64 if full else 8
        while True:
            pilot = [child(case,arm,calls,"pilot",None) for arm in (candidate,"other")]
            service = min(row["child_cpu_ns"] for row in pilot)
            if service >= floor:
                break
            calls = min(calls*16,max(calls*2,ceil(calls*floor/service)))
        calibrated[case] = max(1,ceil(target*calls/service))
    while queue:
        case, block, order = queue.popleft()
        quiet_sibling(args.sibling, full)
        pair = [child(case,arm,calibrated[case],"full",block) for arm in order]
        ok = admitted(pair)
        groups.append(dict(case=case, block=block, order=order, accepted=ok, children=[len(rows)-2,len(rows)-1]))
        if ok:
            accepted[case].append({r["arm"]:r["region_ns"]/r["calls"] for r in pair})
        else:
            queue.append((case,block,order))
    paired = [dict(other=other, label=cfg["labels"][mode], layout=layout, calls=calibrated[case],
                   pairs=len(accepted[case]), values=pair_summary(accepted[case],candidate))
              for case in cases for other,_,mode,layout in [case]]
    return dict(pilot_target_child_cpu_ns=target, observations=rows, groups=groups, paired=paired)


def shipping_clock(args, original, products, roles):
    cfg = original["config"]
    full = args.profile == "original"
    modes = range(7) if full else (6,)
    cells = list(product(modes,cfg["layouts"]))
    blocks = 8 if full else 2
    rng = random.Random(cfg["seed"]+args.seed_offset)
    queue = deque((cell, block) for cell in cells for block in range(blocks))
    order = list(queue)
    rng.shuffle(order)
    queue = deque(order)
    rows, groups, calls, pairs = [], [], {}, defaultdict(list)
    for mode, layout in cells:
        pilot = [observe(args,products[role]["entries"][layout]["executable"],cfg["case_args"][mode],8,
                         original["digests"][str(mode)]) for role in roles]
        calls[mode,layout] = max(1,ceil(25_000_000*8/min(row["child_cpu_ns"] for row in pilot)))
        for role,row in zip(roles,pilot,strict=True):
            rows.append(dict(role=role, mode=mode, layout=layout, phase="pilot", **row))
    while queue:
        (mode,layout),block = queue.popleft()
        offset = (block // 2) % len(roles)
        rotation = roles[offset:]+roles[:offset]
        if block % 2: rotation=rotation[::-1]
        positions=[]
        for role in rotation:
            row=observe(args,products[role]["entries"][layout]["executable"],cfg["case_args"][mode],
                        calls[mode,layout],original["digests"][str(mode)])
            positions.append(len(rows));rows.append(dict(role=role, mode=mode, layout=layout, phase="full",block=block,**row))
        ok=admitted([rows[i] for i in positions])
        groups.append(dict(mode=mode, layout=layout, block=block, accepted=ok, children=positions))
        if ok:
            pairs[mode,layout].append({rows[i]["role"]:rows[i]["region_ns"]/rows[i]["calls"] for i in positions})
        else:
            queue.append(((mode,layout),block))
    summary=[]
    for (mode,layout),values in pairs.items():
        for role in roles:
            comparisons={other:median(v[role]/v[other] for v in values) for other in roles if other!=role}
            summary.append(dict(label=cfg["labels"][mode],layout=layout,role=role,pairs=len(values),
                                median_ns=median(v[role] for v in values),paired_to=comparisons))
    return dict(pilot_target_child_cpu_ns=25_000_000, observations=rows, groups=groups, paired=summary)
