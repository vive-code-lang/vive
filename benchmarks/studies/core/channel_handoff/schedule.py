"""Run complete receiver handoffs with the published placement and provider controls."""
import json
import os
import re
from pathlib import Path
import statistics
import sys
import tempfile


COHORTS = ("languages", "provider", "all")


def reverse_branches(source, target):
    """Exchange the two joined tasks while preserving their common failure continuations."""
    text = source.read_text()
    pattern = r"^(  parallel )([^|\n]+?) \| ([^\n]+?) -> (\S+ \S+ \S+ \S+ \S+)$"
    joined = re.search(pattern, text, re.M)
    ends = joined[4].split()
    if ends[1:4] != [ends[1]] * 3:
        raise ValueError("handoff tasks have different started-failure continuations")
    text = text[:joined.start()] + f"{joined[1]}{joined[3]} | {joined[2]} -> {joined[4]}" + text[joined.end():]
    for line in source.read_text().splitlines():
        if line.startswith("import "):
            imported = (source.parent / line.removeprefix("import ")).resolve()
            text = text.replace(line + "\n", "import " + os.path.relpath(imported, target.parent) + "\n")
    target.write_text(text)
    return target


def placements():
    available = sorted(os.sched_getaffinity(0))

    def physical(cpu):
        path = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        return tuple((path / key).read_text().strip() for key in ("physical_package_id", "core_id"))

    first = available[0]
    second = next((cpu for cpu in available if physical(cpu) != physical(first)), None)
    if second is None:
        raise ValueError("handoff placement needs two eligible physical cores")
    return first, second


def measure(builder, executable, driver, *, cohorts, full, calls, warmups):
    first, second = placements()
    rows = []
    for cohort in cohorts:
        raw = builder.out / f"handoff-{cohort}.jsonl"
        with tempfile.TemporaryDirectory(dir=builder.out) as scratch:
            fresh = Path(scratch) / "samples.jsonl"
            builder.run([sys.executable, "-I", "-S", "-B", driver, executable, fresh, "--cpus", f"{first},{second}",
                         "--calls", calls, "--arms", cohort, *([] if full else ["--quick"])])
            fresh.replace(raw)
        for line in raw.read_text().splitlines():
            row = json.loads(line)
            rows.append(dict(cohort=cohort, implementation=row["arm"],
                             cpus=[first] if row["placement"] == "one" else [first, second],
                             placement=row["placement"], block=row["block"], position=row["position"],
                             seed=row["seed"], digest=row["digest"], handoffs=row["calls"],
                             excluded_warmups=warmups, wall_ns=row["wall_ns"], process_cpu_ns=row["cpu_ns"],
                             voluntary_switches=row["voluntary"], involuntary_switches=row["involuntary"]))
    return rows


def paired(rows):
    by_block = {}
    for row in rows:
        block = (row["cohort"], row["placement"], row["block"])
        by_block.setdefault(block, {})[row["implementation"]] = row
    samples = {}
    for (cohort, placement, _), arms in by_block.items():
        vive = arms["vive"]
        for name, reference in arms.items():
            if name == "vive":
                continue
            key = cohort, placement, name
            data = samples.setdefault(key, {"wall_ns": [], "process_cpu_ns": []})
            if (vive["seed"], vive["digest"]) != (reference["seed"], reference["digest"]):
                raise ValueError("handoff controls did not consume and return the same words")
            for metric in data:
                data[metric].append(vive[metric] / reference[metric])
    result = []
    for (cohort, placement, name), metrics in samples.items():
        summary = {}
        for metric, values in metrics.items():
            quartiles = statistics.quantiles(values, n=4, method="inclusive")
            summary[metric] = dict(median=statistics.median(values), q1=quartiles[0], q3=quartiles[2])
        result.append(dict(cohort=cohort, placement=placement, reference=name, blocks=len(values),
                           same_provider=(name == "hand"), vive_over_reference=summary))
    return result
