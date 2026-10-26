"""Predeclared paired analysis of retained query-policy measurement directories.

No measurements are launched. Ratios are per completed operation, numerator /
denominator, paired within a block. A ratio below one means lower measured cost.
"""

import argparse
from collections import Counter, defaultdict
import csv
import itertools
import json
import math
from pathlib import Path
import statistics


ARMS = ("original", "scalar", "native")
PAIRS = (("scalar", "original"), ("native", "scalar"), ("native", "original"))
NODE_CASES = (
    "empty_limit", "immediate_stop", "single_row", "offset_page",
    "exhausted_offset", "full_stream", "empty_indexed", "single_indexed",
    "indexed_page", "slow_page", "slow_boundary", "slow_long",
)
PUBLIC_CASES = (
    "empty_limit", "public_zero_unlimited", "single_limit", "offset_page",
    "exhausted_offset", "full_4096", "empty_keyed_backward",
    "single_keyed_backward", "keyed_before_4096", "legacy_before_4096",
    "no_token_backward", "legacy_before_2048",
)
BLOCKS = 24


def read_json(path, issues):
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError) as error:
        issues.append({"source": str(path), "error": str(error)})
        return None


def number(value):
    return type(value) in (int, float) and math.isfinite(value) and value >= 0


def integer(value):
    return type(value) is int and value >= 0


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def load_lane(root, tier):
    issues = []
    plan = read_json(root / "plan.json", issues) or {}
    phases = ("fresh", "initialized") if tier == "node" else ("first", "repeated")
    cases = NODE_CASES if tier == "node" else PUBLIC_CASES
    groups = defaultdict(list)
    for item in plan.get("cells" if tier == "node" else "groups", []):
        key = (item.get("case"), item.get("phase") if tier == "node" else None, item.get("block"))
        groups[key].append(item)
        if (key[0] not in cases or (tier == "node" and key[1] not in phases)
                or not integer(key[2]) or key[2] >= BLOCKS):
            issues.append({"source": str(root / "plan.json"), "error": "Unexpected plan group", "group": item})

    logged = defaultdict(list)
    sample_path = root / "samples.jsonl"
    if sample_path.is_file():
        for line, text in enumerate(sample_path.read_text().splitlines(), 1):
            try:
                item = json.loads(text)
                key = (item.get("case"), item.get("phase") if tier == "node" else None,
                       item.get("block"), item.get("arm"))
                logged[key].append((item, f"{sample_path}:{line}"))
                if (key[0] not in cases or key[3] not in ARMS
                        or (tier == "node" and key[1] not in phases)
                        or not integer(key[2]) or key[2] >= BLOCKS):
                    issues.append({"source": f"{sample_path}:{line}", "error": "Unexpected sample identity"})
            except (ValueError, AttributeError) as error:
                issues.append({"source": f"{sample_path}:{line}", "error": str(error)})
    else:
        issues.append({"source": str(sample_path), "error": "Missing sample log"})

    protocol = read_json(root / "protocol.json", issues) if tier == "public" else None
    ticks_per_second = protocol.get("cpu_ticks_per_second") if protocol else None
    expected_queries = {}
    if tier == "public":
        expected = read_json(root.parent / "cases.json", issues)
        if expected:
            expected_queries = {item["name"]: item["query"] for item in expected}

    cells, samples = [], []
    for case in cases:
        plan_phases = phases if tier == "node" else (None,)
        for plan_phase in plan_phases:
            cell_issues = []
            orders = []
            for block in range(BLOCKS):
                found = groups[(case, plan_phase, block)]
                if len(found) != 1:
                    cell_issues.append(f"block {block}: expected one plan group, found {len(found)}")
                elif Counter(found[0].get("order", [])) != Counter(ARMS):
                    cell_issues.append(f"block {block}: invalid arm order")
                else:
                    orders.append(tuple(found[0]["order"]))
            if Counter(orders) != Counter(list(itertools.permutations(ARMS)) * 4):
                cell_issues.append("Plan must contain every arm permutation exactly four times")
            if tier == "node":
                counts = [item.get("repetitions") for block in range(BLOCKS)
                          for item in groups[(case, plan_phase, block)]]
                if not counts or any(not integer(count) or count == 0 for count in counts) or len(set(counts)) != 1:
                    cell_issues.append("Node repetitions must be one fixed positive count per cell")

            for phase in ((plan_phase,) if tier == "node" else phases):
                cell_samples = []
                for block in range(BLOCKS):
                    found = groups[(case, plan_phase, block)]
                    group = found[0] if len(found) == 1 else {}
                    order = group.get("order", [])
                    for arm in ARMS:
                        key = (case, plan_phase, block, arm)
                        entries = logged[key]
                        reasons = []
                        if tier == "node":
                            raw = root / "raw" / f"{case}-{phase}-{block:02d}-{arm}"
                            result_path, receipt_path = raw / "stdout", raw / "command.json"
                        else:
                            raw = root / case / f"block-{block:02d}" / arm
                            result_path, receipt_path = raw / "sample.json", raw / "server.json"
                        data = entries[0][0] if len(entries) == 1 else None
                        source = entries[0][1] if len(entries) == 1 else str(result_path)
                        if len(entries) > 1:
                            reasons.append("duplicate_samples")
                        elif not entries:
                            reasons.append("missing_sample")
                            if result_path.is_file():
                                data = read_json(result_path, issues)
                                reasons.append("unlogged_raw_result")
                        if not result_path.is_file():
                            reasons.append("missing_raw_result")
                        elif len(entries) == 1:
                            raw_result = read_json(result_path, issues)
                            expected_raw = ({key: value for key, value in data.items()
                                             if key not in ("arm", "block", "position")}
                                            if tier == "node" else data)
                            if raw_result is None or canonical(raw_result) != canonical(expected_raw):
                                reasons.append("raw_result_mismatch")
                        receipt = read_json(receipt_path, issues) if receipt_path.is_file() else None
                        if receipt is None:
                            reasons.append("missing_process_receipt")
                        elif receipt.get("exit") != 0:
                            reasons.append("process_failure")
                        elif tier == "node" and receipt.get("status") != "complete":
                            reasons.append("incomplete_process")

                        row = {"tier": tier, "case": case, "phase": phase, "block": block,
                               "arm": arm, "source": source, "raw_result": str(result_path),
                               "process_receipt": str(receipt_path), "order": order,
                               "wall_ns_per_unit": None, "cpu_ns_per_unit": None,
                               "completed": None, "work": None}
                        if not group or Counter(order) != Counter(ARMS):
                            reasons.append("invalid_plan_group")
                        if data is not None:
                            if data.get("case") != case or (tier == "node" and data.get("phase") != phase):
                                reasons.append("result_identity_mismatch")
                            if data.get("position") != (order.index(arm) if arm in order else None):
                                reasons.append("position_mismatch")
                            if tier == "node":
                                units = data.get("completed")
                                count = group.get("repetitions")
                                if (not integer(count) or count == 0 or units != count
                                        or data.get("requested") != count or data.get("attempted") != count):
                                    reasons.append("work_count_mismatch")
                                if data.get("error") is not None:
                                    reasons.append("node_failure")
                                if any(data.get(field) is not None for field in ("allocations", "observation", "child_polls")):
                                    reasons.append("instrumented_timing_sample")
                                work = {field: data.get(field) for field in (
                                    "completed", "requested", "digest", "rows_total", "next_calls_last",
                                    "batch_limit", "timed_intervals", "fixture_rows", "eligible_child_rows",
                                )}
                                if any(not integer(value) for value in work.values()):
                                    reasons.append("missing_or_invalid_work_metadata")
                                batch_limit, intervals = data.get("batch_limit"), data.get("timed_intervals")
                                if (not integer(batch_limit) or batch_limit == 0 or not integer(intervals)
                                        or not integer(units) or intervals != (units + batch_limit - 1) // batch_limit):
                                    reasons.append("batch_interval_mismatch")
                                if data.get("initialized_outside_timing") != (units if phase == "initialized" else 0):
                                    reasons.append("setup_count_mismatch")
                                wall, cpu = data.get("elapsed_ns"), data.get("cpu_ns")
                            else:
                                expected_units = 1 if phase == "first" else 64
                                observed = data.get(phase, {})
                                units = observed.get("completed")
                                row["expected_units"] = expected_units
                                if data.get("status") != "ok" or data.get("warmups_completed") != 3:
                                    reasons.append("public_cell_failure")
                                if data.get("arm_order") != order:
                                    reasons.append("arm_order_mismatch")
                                if any(observed.get(field) != expected_units for field in (
                                        "attempted", "completed_transport", "completed", "exact_results_checked")):
                                    reasons.append("work_count_mismatch")
                                if any(len(observed.get(field, [])) != expected_units for field in (
                                        "request_wall_ns", "response_bytes", "client_socket_addresses")):
                                    reasons.append("request_array_count_mismatch")
                                if data.get("query") != expected_queries.get(case):
                                    reasons.append("query_mismatch")
                                work = {"completed": observed.get("completed"), "query": data.get("query"),
                                        "exact_results_checked": observed.get("exact_results_checked")}
                                wall = observed.get("batch_wall_ns")
                                ticks = observed.get("server_cpu_ticks")
                                cpu = ticks * 1_000_000_000 / ticks_per_second if (
                                    integer(ticks) and number(ticks_per_second) and ticks_per_second > 0) else None
                                row["server_cpu_ticks"] = ticks
                            row.update(completed=units, work=work)
                            if integer(units) and units > 0:
                                if number(wall):
                                    row["wall_ns_per_unit"] = wall / units
                                else:
                                    reasons.append("missing_wall_measurement")
                                if number(cpu):
                                    row["cpu_ns_per_unit"] = cpu / units
                                else:
                                    row["cpu_issue"] = "missing_cpu_measurement"
                        row["reasons"] = sorted(set(reasons))
                        row["valid"] = not reasons
                        cell_samples.append(row)
                cells.append({"tier": tier, "case": case, "phase": phase,
                              "plan_issues": cell_issues, "samples": cell_samples})
                samples.extend(cell_samples)
    return {"tier": tier, "source": str(root), "plan": str(root / "plan.json"),
            "sample_log": str(sample_path), "protocol": str(root / "protocol.json") if tier == "public" else None,
            "expected_queries": str(root.parent / "cases.json") if tier == "public" else None,
            "issues": issues, "cells": cells}, samples


def distribution(values):
    if not values:
        return {"median": None, "q1": None, "q3": None}
    quartiles = statistics.quantiles(values, n=4, method="inclusive") if len(values) > 1 else [values[0]] * 3
    return {"median": statistics.median(values), "q1": quartiles[0], "q3": quartiles[2]}


def analyze(cells):
    pairs, summaries = [], []
    for cell in cells:
        grouped = defaultdict(dict)
        for row in cell["samples"]:
            grouped[row["block"]][row["arm"]] = row
        for numerator, denominator in PAIRS:
            for metric in ("wall", "cpu"):
                current = []
                for block in range(BLOCKS):
                    arms = grouped[block]
                    left, right = arms[numerator], arms[denominator]
                    reasons = sorted({reason for row in arms.values() for reason in row["reasons"]})
                    if len({canonical(row["work"]) for row in arms.values()}) != 1:
                        reasons.append("different_work")
                    n, d = left[f"{metric}_ns_per_unit"], right[f"{metric}_ns_per_unit"]
                    order = left["order"]
                    stratum = ("numerator_first" if order.index(numerator) < order.index(denominator)
                               else "denominator_first") if Counter(order) == Counter(ARMS) else None
                    if not reasons and (n is None or d is None):
                        reasons.append("missing_metric")
                    if not reasons and cell["tier"] == "public" and metric == "cpu" and (n == 0 or d == 0):
                        reasons.append("zero_cpu_resolution")
                    elif not reasons and d == 0:
                        reasons.append("zero_denominator")
                    row = {"tier": cell["tier"], "case": cell["case"], "phase": cell["phase"],
                           "block": block, "comparison": f"{numerator}/{denominator}", "metric": metric,
                           "stratum": stratum, "numerator_ns_per_unit": n, "denominator_ns_per_unit": d,
                           "ratio": n / d if not reasons else None, "reasons": reasons,
                           "sources": [arms[arm]["source"] for arm in ARMS]}
                    current.append(row)
                pairs.extend(current)
                for stratum in ("all", "numerator_first", "denominator_first"):
                    selected = [row for row in current if stratum == "all" or row["stratum"] == stratum]
                    values = [row["ratio"] for row in selected if row["ratio"] is not None]
                    counts = Counter(reason for row in selected for reason in set(row["reasons"]))
                    summaries.append({"tier": cell["tier"], "case": cell["case"], "phase": cell["phase"],
                                      "comparison": f"{numerator}/{denominator}", "metric": metric,
                                      "stratum": stratum, "planned_pairs": BLOCKS if stratum == "all" else 12,
                                      "pair_slots": len(selected), "resolved_pairs": len(values),
                                      "zero_numerator_pairs": sum(row["numerator_ns_per_unit"] == 0 for row in selected),
                                      "zero_denominator_pairs": sum(row["denominator_ns_per_unit"] == 0 for row in selected),
                                      "missing_sample_blocks": counts["missing_sample"],
                                      "failed_blocks": sum(any(reason in row["reasons"] for reason in (
                                          "process_failure", "node_failure", "public_cell_failure")) for row in selected),
                                      "different_work_blocks": counts["different_work"],
                                      "unresolved_reasons": dict(counts), "plan_issues": cell["plan_issues"],
                                      "complete": not cell["plan_issues"] and len(values) == (BLOCKS if stratum == "all" else 12),
                                      **distribution(values)})
    return pairs, summaries


def write_csv(path, rows):
    fields = list(dict.fromkeys(key for row in rows for key in row))
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=fields)
        writer.writeheader()
        for row in rows:
            writer.writerow({key: canonical(value) if isinstance(value, (list, dict)) else value
                             for key, value in row.items()})


def render(report):
    lines = ["# Query-policy paired costs", "", f"Collection status: **{report['status']}**; "
             f"all metric ratios resolved: **{report['all_ratios_resolved']}**.", "", report["method"], "",
             "Incomplete cells remain visible; their available ratios are diagnostic partial results. "
             "Public CPU pairs with either side zero are unresolved, not replaced or dropped silently. "
             "No aggregate score, significance test, database-wide speedup or allocation-balance claim is made.", "",
             "| Tier / case / phase | Metric | Ratio | Median [Q1, Q3] | Resolved | N first / D first medians |", 
             "| --- | --- | --- | --- | --- | --- |"]
    index = {(r["tier"], r["case"], r["phase"], r["metric"], r["comparison"], r["stratum"]): r
             for r in report["summaries"]}
    def fmt(value):
        return "unresolved" if value is None else f"{value:.4g}"
    for row in report["summaries"]:
        if row["stratum"] != "all":
            continue
        key = (row["tier"], row["case"], row["phase"], row["metric"], row["comparison"])
        first = index[(*key, "numerator_first")]["median"]
        second = index[(*key, "denominator_first")]["median"]
        lines.append(f"| {row['tier']} / {row['case']} / {row['phase']} | {row['metric']} | "
                     f"{row['comparison']} | {fmt(row['median'])} [{fmt(row['q1'])}, {fmt(row['q3'])}] | "
                     f"{row['resolved_pairs']}/24 | {fmt(first)} / {fmt(second)} |")
    lines.extend(["", "## Evidence and limits", ""])
    for lane in report["lanes"]:
        lines.append(f"- {lane['tier']}: `{lane['source']}`; {len(lane['issues'])} input/receipt issues.")
    lines.extend(["", "Full per-block values, missing/failure reasons and raw source paths are in report.json, "
                  "samples.csv and pairs.csv. ratios.csv includes both order strata and inclusive quartiles.", "",
                  "Allocation audits are separate instrumented executions. Their requested bytes/calls/frees "
                  "do not measure peak/live storage or prove leak freedom; initialized-phase frees may release "
                  "objects allocated during excluded setup. Public CPU uses raw process ticks and the retained "
                  "tick rate; node CPU uses its measured process nanoseconds. Public result equivalence relies "
                  "on the runner's exact-results checks and identical query, since timing samples do not retain "
                  "all response bodies."])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--node", type=Path, help="run.py measure output directory")
    parser.add_argument("--public", type=Path, help="public.py WORK/measured directory")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.node is None and args.public is None:
        parser.error("Supply --node and/or --public")
    args.output.mkdir(parents=True, exist_ok=False)
    lanes, samples = [], []
    for tier in ("node", "public"):
        path = getattr(args, tier)
        if path is not None:
            lane, rows = load_lane(path.resolve(), tier)
            lanes.append(lane)
            samples.extend(rows)
    pairs, summaries = analyze([cell for lane in lanes for cell in lane["cells"]])
    collection_complete = all(not lane["issues"] for lane in lanes) and all(
        not cell["plan_issues"] and all(row["valid"] for row in cell["samples"])
        for lane in lanes for cell in lane["cells"])
    collection_complete = collection_complete and not any(
        "different_work" in row["reasons"] or "missing_metric" in row["reasons"] for row in pairs)
    report = {"method": "Median of within-block per-completed-operation cost ratios (numerator / denominator; "
              "below1 means lower cost). Q1/Q3 use inclusive linear-interpolated quartiles. "
              "All three arms must complete identical work before a block contributes. "
              "Order strata distinguish numerator-before-denominator from denominator-before-numerator.",
              "complete": collection_complete,
              "status": "complete" if collection_complete else "incomplete",
              "expected_blocks_per_cell": BLOCKS, "expected_arms_per_block": len(ARMS),
              "all_ratios_resolved": all(row["complete"] for row in summaries),
              "lanes": [{key: value for key, value in lane.items() if key != "cells"} for lane in lanes],
              "samples": samples, "pairs": pairs, "summaries": summaries}
    (args.output / "report.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    write_csv(args.output / "samples.csv", samples)
    write_csv(args.output / "pairs.csv", pairs)
    write_csv(args.output / "ratios.csv", summaries)
    (args.output / "report.md").write_text(render(report))
    return 0 if report["complete"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
