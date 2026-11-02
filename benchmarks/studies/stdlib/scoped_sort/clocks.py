import random
import sys
from pathlib import Path
from statistics import median

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from benchmarks.studies.stdlib.child_clock import busy, child_cpu, observe


def measure(args, original, cases, programs, batches, cohort):
    arms = list(programs[cases[0]][original["config"]["layouts"][0]])
    rng = random.Random(args.seed)
    rng.shuffle(arms)
    jobs = [(i, layout, block) for i in cases for layout in original["config"]["layouts"] for block in range(args.blocks)]
    rng.shuffle(jobs)
    rows, groups = [], []
    cursor = 0
    while cursor < len(jobs):
        index, layout, block = jobs[cursor]
        label = original["config"]["labels"][index]
        case = original["config"]["case_args"][index]
        shift = block % len(arms)
        order = arms[shift:] + arms[:shift]
        if block // len(arms) % 2: order = order[::-1]
        if cohort in ("historical", "recovered"):
            original_order = original["protocol"]["orders"][block % len(original["protocol"]["orders"])]
            order = ["historical" if arm == "vive" else "rust" for arm in original_order]
        calls = max(1, batches[index, layout] // args.batch_divisor)
        observations = []
        for role in order:
            row = observe(args, programs[index][layout][role], case, calls, int(original["digests"][str(index)]))
            observations.append(dict(row, arm=role, index=index, label=label, layout=layout, block=block, attempt=cursor))
        accepted = all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in observations)
        groups.append(dict(index=index, layout=layout, block=block, attempt=cursor, order=order, accepted=accepted))
        for row in observations: row["accepted"] = accepted
        rows.extend(observations)
        if not accepted:
            jobs.append((index, layout, block))
            if len(jobs) > 30 * args.blocks * len(cases) * len(original["config"]["layouts"]):
                raise RuntimeError("The requested physical CPU did not admit the sort pairs")
        cursor += 1
    times, by_case = {}, {}
    for row in rows:
        if row["accepted"]: times.setdefault((row["index"], row["layout"], row["block"]), {})[row["arm"]] = row["region_ns"] / row["calls"]
    for (i, layout, block), entries in times.items():
        for role, value in entries.items():
            item = by_case.setdefault((i, layout, role), ([], [], []))
            item[0].append(value)
            item[1].append(value / entries["rust"])
            if "cpp" in entries: item[2].append(value / entries["cpp"])
    medians = [{"index": i, "label": original["config"]["labels"][i], "layout": layout, "arm": role,
                "median_region_ns": median(v[0]), "paired_vs_rust": median(v[1]),
                "paired_vs_cpp": median(v[2]) if v[2] else None} for (i, layout, role), v in sorted(by_case.items())]
    return {"cohort": cohort, "groups": groups, "rows": rows, "medians": medians}
