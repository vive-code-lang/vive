"""Analyze fixed-repeat planner cohorts without running benchmarks.

Each cell retains paired ratios in repeat order. Confidence intervals concern
the median of those repeat-level ratios, not individual calls within a batch.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path
from statistics import median


VARIANTS = ("rust-original", "rust-shortcircuit", "vive-host")
CONTROLS = VARIANTS[:2]
CONFIDENCE = Fraction(95, 100)
OWNER_BOUND = Fraction(21, 20)
FOCUS = {"forward", "reverse"}
SHAPES = ("forward", "reverse", "reject-field", "reject-direction", "later-candidate")
MODES = ("retained-planner", "fresh-planner")


def coverage(n, rank):
    """Continuous-case coverage of [R_(rank), R_(n-rank+1)]."""
    if rank == 0:
        return Fraction(1)
    tail = sum(comb(n, j) for j in range(rank))
    return 1 - Fraction(2 * tail, 2**n)


def interval_ranks(n):
    """Choose the narrowest symmetric rank interval with coverage >= 95%."""
    if n < 1:
        raise ValueError("a median requires at least one paired repeat")
    rank = 0
    for candidate in range(1, (n + 1) // 2 + 1):
        if coverage(n, candidate) >= CONFIDENCE:
            rank = candidate
        else:
            break
    return rank, n - rank + 1, coverage(n, rank)


def median_interval(ratios):
    ordered = sorted(ratios)
    lo_rank, hi_rank, achieved = interval_ranks(len(ordered))
    return {
        "lower": float(ordered[lo_rank - 1]) if lo_rank else 0.0,
        "upper": float(ordered[hi_rank - 1]) if lo_rank else None,
        "unbounded": lo_rank == 0,
        "order_statistic_ranks_1_based": [lo_rank, hi_rank],
        "coverage_lower_bound_under_iid": float(achieved),
        "exact_continuous_coverage_fraction": str(achieved),
        "nominal_level": float(CONFIDENCE),
        "pointwise_unadjusted": True,
    }


def upper_bound_rank(n):
    """Smallest j with P[Binomial(n, 1/2) <= j-1] >= 95%."""
    if n < 1:
        raise ValueError("a median requires at least one paired repeat")
    cumulative = 0
    for rank in range(1, n + 1):
        cumulative += comb(n, rank - 1)
        achieved = Fraction(cumulative, 2**n)
        if achieved >= CONFIDENCE:
            return rank, achieved
    return n + 1, Fraction(1)


def median_upper_bound(ratios):
    ordered = sorted(ratios)
    rank, achieved = upper_bound_rank(len(ordered))
    return {
        "upper": float(ordered[rank - 1]) if rank <= len(ordered) else None,
        "unbounded": rank > len(ordered),
        "upper_order_statistic_rank_1_based": rank,
        "coverage_lower_bound_under_iid": float(achieved),
        "exact_continuous_coverage_fraction": str(achieved),
        "nominal_level": float(CONFIDENCE),
        "direction": "one-sided upper",
        "pointwise_unadjusted": True,
    }


def owner_upper_bound_assessment(ratios):
    ordered = sorted(ratios)
    rank, _ = upper_bound_rank(len(ordered))
    supported = rank <= len(ordered) and ordered[rank - 1] <= OWNER_BOUND
    return {
        "maximum_median_ratio": float(OWNER_BOUND),
        "assessment": "supports_pointwise_conditional_bound" if supported else "unresolved",
        "basis": "Separate exact one-sided95% upper confidence bound; an upper bound above1.05 is not contrary evidence.",
    }


def owner_bound_assessment(ratios):
    ordered = sorted(ratios)
    lo_rank, hi_rank, _ = interval_ranks(len(ordered))
    if lo_rank == 0:
        state = "unresolved"
    elif ordered[hi_rank - 1] <= OWNER_BOUND:
        state = "supports_pointwise_conditional_bound"
    elif ordered[lo_rank - 1] > OWNER_BOUND:
        state = "contrary_to_bound"
    else:
        state = "unresolved"
    return {"maximum_median_ratio": float(OWNER_BOUND), "assessment": state,
            "basis": "Existing two-sided exact-rank median interval; not a separately constructed one-sided CI."}


def analyze(path, expected_repeats):
    data = json.loads(path.read_text())
    if data.get("complete") is not True:
        raise ValueError(f"{path}: incomplete cohorts are not analyzed")
    if data["repeats"] != expected_repeats:
        raise ValueError(f"{path}: expected {expected_repeats} declared repeats")
    groups = defaultdict(lambda: defaultdict(dict))
    meta = {}
    for row in data["timings"]:
        key = (row["workload"], row["mode"])
        variant, repeat = row["implementation"], row["repeat"]
        if variant not in VARIANTS or repeat in groups[key][variant]:
            raise ValueError(f"{path}: unexpected variant or duplicate row: {key}, {variant}, {repeat}")
        if row["iterations"] <= 0 or row["elapsed_ns"] <= 0:
            raise ValueError(f"{path}: nonpositive timing or iteration count")
        groups[key][variant][repeat] = Fraction(row["elapsed_ns"], row["iterations"])
        facts = (row["site"], row["order_fields"], row["case"],
                 row.get("sample_kind", "warm-plan-construction-and-drop"),
                 row["iterations"], row.get("plan_drop_included", True))
        if key in meta and meta[key] != facts:
            raise ValueError(f"{path}: incompatible rows within {key}")
        meta[key] = facts
    expected_cells = {(f"{site}-{width:02}-{shape}", mode)
                      for site, width, shape, mode in
                      product(("root", "child"), (2, 16), SHAPES, MODES)}
    selection = "full-40-cell-matrix"
    declared = data.get("selected_cells")
    if declared is not None:
        selected = {(entry["workload"], entry["mode"]) for entry in declared}
        requested = {(f"{site}-16-forward", mode) for site, mode in product(("root", "child"), MODES)}
        if len(declared) != 4 or selected != requested:
            raise ValueError(f"{path}: selected_cells must declare exactly the four owner-requested first-call cells")
        if any(facts[3] != "process-first-plan" for facts in meta.values()):
            raise ValueError(f"{path}: selected-cell mode is only allowed for process-first samples")
        expected_cells = requested
        selection = "owner-requested-four-first-call-cells"
    if set(groups) != expected_cells:
        raise ValueError(f"{path}: missing or unexpected cells for {selection}")
    expected_ids = set(range(expected_repeats))
    cells = []
    for key, variants in sorted(groups.items()):
        if set(variants) != set(VARIANTS):
            raise ValueError(f"{path}: missing variant for {key}")
        if any(set(rows) != expected_ids for rows in variants.values()):
            raise ValueError(f"{path}: every variant must contain exactly repeats 0..{expected_repeats-1}")
        site, width, shape, kind, iterations, drop = meta[key]
        cell = {
            "workload": key[0], "mode": key[1], "site": site,
            "order_fields": width, "case": shape, "sample_kind": kind,
            "iterations_per_repeat": iterations, "plan_drop_included": drop,
            "predeclared_focus": shape in FOCUS,
            "owner_bound_target": width == 16 and shape == "forward",
            "median_ns_per_plan": {v: float(median(variants[v].values())) for v in VARIANTS},
            "comparisons": {},
        }
        for control in CONTROLS:
            pairs = []
            ratios = []
            for repeat in sorted(expected_ids):
                vive, baseline = variants["vive-host"][repeat], variants[control][repeat]
                ratio = vive / baseline
                ratios.append(ratio)
                pairs.append({"repeat": repeat, "vive_ns_per_plan": float(vive),
                              "control_ns_per_plan": float(baseline), "ratio": float(ratio)})
            cell["comparisons"][control] = {
                "n_paired_repeats": len(ratios),
                "ratio_direction": "vive-host / control; below 1 favors Vive",
                "median_of_paired_ratios": float(median(ratios)),
                "median_ci": median_interval(ratios),
                "one_sided_median_upper_bound": median_upper_bound(ratios),
                "observed_min_max": [float(min(ratios)), float(max(ratios))],
                "ratio_of_separate_medians": float(median(variants["vive-host"].values()) /
                                                    median(variants[control].values())),
                "ordered_pairs": pairs,
            }
            if cell["owner_bound_target"]:
                cell["comparisons"][control]["owner_bound_assessment"] = owner_bound_assessment(ratios)
                cell["comparisons"][control]["owner_one_sided_bound_assessment"] = owner_upper_bound_assessment(ratios)
        cells.append(cell)
    return {
        "source": str(path.resolve()), "scope": data["scope"],
        "selection": selection, "cell_count": len(cells),
        "selected_cells_metadata": declared,
        "repeats": expected_repeats, "cells": cells,
        "source_metadata": {k: data[k] for k in
                            ("rust_revision", "profile", "rustc", "host", "machine", "cpu_model", "affinity",
                             "build_metadata_path", "build_launch_metadata", "exact_sources", "binding_inlining",
                             "runner_command", "started_at", "finished_at")
                            if k in data},
    }


def render_markdown(report):
    out = ["# Paired planner median ratios", "", report["interpretation"], "",
           "Each interval is pointwise and unadjusted. Warm results retain all 40 cells. The final first-call cohort contains only the four explicitly declared owner-requested cells.",
           "Other first-call cells remain in the separate exploratory seven-repeat report; they receive no 31-repeat coverage claim.", ""]
    for dataset in report["datasets"]:
        out += [f"## {Path(dataset['source']).name}", "", dataset["scope"], "",
                "| Cell | Mode | Focus | Control | n | Median paired ratio | Two-sided interval | Two-sided coverage | One-sided upper | Upper coverage | Owner bound: two-sided / one-sided |",
                "| --- | --- | --- | --- | ---: | ---: | --- | ---: | ---: | ---: | --- |"]
        for cell in dataset["cells"]:
            for control, comparison in cell["comparisons"].items():
                ci = comparison["median_ci"]
                upper = "inf" if ci["upper"] is None else f"{ci['upper']:.4f}"
                assessment = comparison.get("owner_bound_assessment", {}).get("assessment", "")
                bound = comparison["one_sided_median_upper_bound"]
                bound_value = "inf" if bound["upper"] is None else f"{bound['upper']:.6f}"
                one_sided_assessment = comparison.get("owner_one_sided_bound_assessment", {}).get("assessment", "")
                out.append(f"| {cell['workload']} | {cell['mode']} | {'yes' if cell['predeclared_focus'] else ''} | "
                           f"{control} | {comparison['n_paired_repeats']} | {comparison['median_of_paired_ratios']:.4f} | "
                           f"[{ci['lower']:.4f}, {upper}] | {ci['coverage_lower_bound_under_iid']:.6f} | "
                           f"{bound_value} | {bound['coverage_lower_bound_under_iid']:.6f} | {assessment} / {one_sided_assessment} |")
        out.append("")
    out += ["## Assumptions and limits", ""]
    out += [f"- {item}" for item in report["assumptions_and_limits"]]
    return "\n".join(out) + "\n"


def self_check():
    assert interval_ranks(7) == (1, 7, Fraction(63, 64))
    # An independent enumeration of all seven-observation sign patterns.
    rank, _, exact = interval_ranks(7)
    covered = sum(rank <= sum(bits) <= 7 - rank for bits in product((0, 1), repeat=7))
    assert Fraction(covered, 2**7) == exact
    for n in range(1, 65):
        rank, _, exact = interval_ranks(n)
        assert exact >= CONFIDENCE
        if rank < (n + 1) // 2:
            assert coverage(n, rank + 1) < CONFIDENCE
    assert interval_ranks(31)[:2] == (10, 22)
    assert upper_bound_rank(31)[0] == 21
    assert upper_bound_rank(61)[0] == 38
    rank, achieved = upper_bound_rank(7)
    one_sided_covered = sum(sum(bits) <= rank - 1 for bits in product((0, 1), repeat=7))
    assert Fraction(one_sided_covered, 2**7) == achieved
    for n in range(1, 65):
        rank, achieved = upper_bound_rank(n)
        assert achieved >= CONFIDENCE
        if rank > 1:
            assert Fraction(sum(comb(n, j) for j in range(rank - 1)), 2**n) < CONFIDENCE
    ratios = [Fraction(i, 10) for i in range(1, 8)]
    assert median_interval(ratios)["lower"] == 0.1
    assert median_interval(ratios)["upper"] == 0.7
    assert owner_bound_assessment([Fraction(1)] * 7)["assessment"] == "supports_pointwise_conditional_bound"
    assert owner_bound_assessment([Fraction(11, 10)] * 7)["assessment"] == "contrary_to_bound"
    assert owner_bound_assessment(ratios + [Fraction(2)] * 7)["assessment"] == "unresolved"
    print("Exact-binomial ranks, independent n=7 sign enumeration, and endpoint checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, action="append")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--markdown", type=Path)
    parser.add_argument("--expected-repeats", type=int, default=31)
    parser.add_argument("--cohort-label")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        self_check()
    if not args.input:
        if args.self_check:
            return
        parser.error("--input is required unless only --self-check is requested")
    if not args.output:
        parser.error("--output is required with --input")
    report = {
        "cohort_label": args.cohort_label or f"fixed-{args.expected_repeats}-repeat-confirmation",
        "analysis_version": 3,
        "one_sided_method_fixed_before_final61_review": "2026-10-26 01:50 UTC; added at owner's request before inspecting the final61 data. Earlier two-sided output remains preserved.",
        "interpretation": "The estimand is the median of per-repeat Vive/control latency ratios, not the ratio of separate latency medians. Below 1 favors Vive. No cells are pooled into a win.",
        "method": "For n paired ratios, choose the largest k with 1-2*sum(C(n,j),j=0..k-1)/2^n >= 0.95; report order statistics [k,n-k+1]. Binomial coverage is computed exactly with integers/Fraction. If no finite interval reaches 95%, report the whole positive support.",
        "one_sided_method": "Separately choose the smallest j with sum(C(n,r),r=0..j-1)/2^n >=0.95 and report R_(j) as the upper confidence bound. If no finite bound reaches95%, report infinity. This is not the upper endpoint of the two-sided interval.",
        "stopping_rule": f"Use exactly {args.expected_repeats} complete repeats per cell and variant, independent of result; no extension or early stopping based on interval signs.",
        "predeclared_focus": "The original focus is root/child x width 2/16 x forward/reverse x retained/fresh = 16 cells in a full matrix. Warm retains all40; final first-call data may contain only the exact four owner-requested width16-forward cells declared in selected_cells metadata.",
        "exploratory_first_call_reference": "paired-uncertainty-pilot7.json retains all initial seven-repeat first-call cells, including the other12 original focus cells; they are not combined with or assigned31-repeat coverage.",
        "owner_requested_bound": {
            "introduced_at": "2026-10-26 01:44 UTC, during collection and before completed fixed-cohort analysis",
            "maximum_median_ratio": float(OWNER_BOUND),
            "targets": "width16 forward x root/child x retained/fresh = four cells per dataset; both Rust controls and both warm/first-call datasets",
            "assessment_rule": "Use existing two-sided exact-rank interval: upper<=1.05 supports a pointwise conditional bound; lower>1.05 is contrary; otherwise unresolved.",
            "separate_one_sided_assessment_rule": "On the same four targets, one-sided upper<=1.05 supports the pointwise conditional bound; otherwise unresolved. It cannot establish contrary evidence by itself.",
            "coverage_note": "At n31 this uses ranks10..22 with 97.05506265% two-sided conditional coverage, not a separately constructed one-sided95% interval.",
            "limits": "Owner-requested bound, not an analyst-selected or symmetric equivalence margin. No simultaneous family claim or broad Rust-matching conclusion.",
        },
        "assumptions_and_limits": [
            "Intervals are pointwise and unadjusted: warm has40 cells x2 controls; selected final first-call data has4 cells x2 controls. The original16 focus cells and owner4 targets are still multiple comparisons. These intervals do not provide simultaneous95% coverage or authorize selecting a global winner.",
            "The binomial coverage guarantee assumes independent identically distributed repeat-level paired ratios with a stable population median. For a continuous distribution the stated coverage is exact; ties make it conservative under that model.",
            "Pairing uses the same repeat/workload/mode; variants execute sequentially. Rotation reduces some order imbalance but is not randomization and does not establish independence or stationarity.",
            "Shared-host contention, thermal/frequency changes, allocator state, serial drift and dependence can invalidate nominal coverage. Pairing cannot remove systematic differences that act differently on the variants.",
            "Ordered per-repeat ratios and component timings are retained to inspect drift. No effective sample size, causal correction, log-normal model or outlier exclusion is inferred. Only the explicitly owner-requested 1.05 slowdown bound is assessed on its four named target cells per dataset; it is not equivalence or broad Rust matching.",
            "A batched repeat is one observation even when it contains 5,000 calls. Repeated calls within a batch do not increase n. First-call and warm datasets have different drop/setup boundaries and remain separate.",
            "No log-mean interval is supplied: it would add distributional/independence assumptions without evidence that they hold here.",
        ],
        "datasets": [analyze(path, args.expected_repeats) for path in args.input],
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    if args.markdown:
        args.markdown.write_text(render_markdown(report))
    print("Wrote " + ", ".join(f"{Path(d['source']).name}: {d['cell_count']} cells" for d in report["datasets"]) + "; both controls retained.")


if __name__ == "__main__":
    main()
