"""Run the original paired child clock on independently linked collection clients."""
from collections import defaultdict
import importlib.util
import json
from pathlib import Path
import statistics
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.studies.stdlib.deque_transfer_clock.clock import grade_rows, json_lines

FAMILIES = json.loads((HERE / "families.json").read_text())
ORACLES = json.loads((HERE / "oracles.json").read_text())
FROZEN_ARMS = ("before", "after", "cpp", "rust")


def original_plan(family):
    return json.loads((HERE / "history" / (family["record"] + "-protocol.json")).read_text())


def digest(family):
    values = ORACLES[family["oracle"]]
    return lambda kind, size, mode: values[str(size)][mode]


def comparisons(samples, groups, pairs):
    children = {sample["pid"]: sample for sample in samples}
    durations = defaultdict(lambda: defaultdict(list))
    ratios = defaultdict(lambda: defaultdict(list))
    for group in groups:
        if not group["accepted"]:
            continue
        case = tuple(group["case"])
        trial = {row["arm"]: row["elapsed_ns"] / row["repeats"]
                 for pid in group["pids"] for row in (children[pid],)}
        for arm, ns in trial.items():
            durations[case][arm].append(ns)
        for numerator, denominator in pairs:
            ratios[case][numerator + "/" + denominator].append(trial[numerator] / trial[denominator])
    return [{"case": list(case),
             "median_ns_per_lifetime": {arm: statistics.median(values) for arm, values in by_arm.items()},
             "median_paired_ratio": {pair: statistics.median(values) for pair, values in ratios[case].items()}}
            for case, by_arm in sorted(durations.items())]


def sample(name, sampler, products, output, cpu, *, full=False, selected=None, target_ms=None, seed=None, comparison="original"):
    frozen = comparison != "original"
    family = FAMILIES[name]
    plan = original_plan(family)
    cases = selected or (plan["cases"] if full else family["quick"])
    arms = FROZEN_ARMS if frozen else tuple(family["arms"])
    output.mkdir(parents=True, exist_ok=True)
    for kind, _, _, layout in cases:
        for arm in arms:
            path = output / f"{kind}-{arm}-{layout}"
            if not path.exists():
                path.symlink_to(products(kind, arm, layout).resolve(strict=True))
    spec = importlib.util.spec_from_file_location("collection_sample_clear", sampler)
    clock = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(clock)
    duration = target_ms if target_ms is not None else plan["target_ms"] if full else 60
    clock.measure(output, cpu, [tuple(case) for case in cases], digest(family), duration,
                  modes=dict.fromkeys(arms, 0), seed=plan["seed"] if seed is None else seed, name=name, per_arm_time=True)
    fresh_plan = json.loads((output / (name + "-protocol.json")).read_text())
    samples = json_lines(output / (name + "-samples.jsonl"))
    groups = json_lines(output / (name + "-groups.jsonl"))
    grade = grade_rows(samples, groups, fresh_plan, digest(family))
    pairs = [("after", arm) for arm in ("before", "cpp", "rust")] if frozen else [
        (arms[-2], arm) for arm in arms if arm != arms[-2]]
    result = {"family": name, "comparison": comparison,
              "scope": "selected" if selected else "full" if full else "bounded", "cpu": cpu, "sibling": fresh_plan["sibling"],
              "seed": fresh_plan["seed"], "grade": grade, "cases": comparisons(samples, groups, pairs)}
    (output / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    return result
