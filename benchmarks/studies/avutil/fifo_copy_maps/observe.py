#!/usr/bin/env python3
"""Measure registered FIFO exchanges and aloop commands, or regrade their original process clocks."""
import argparse
import csv
import gzip
from functools import cache
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

from prepare import ARMS, COHORTS, HERE, ORIGINAL, ROOT, directory, original_table

sys.path.insert(0, str(ORIGINAL))
import run as resident
import cli as command
from benchmarks.studies.ffmpeg import sibling_ticks

DATA = HERE.parent / "evidence/fifo/benchmark"
PORT = {"initial-map": "d969caad", "live-map": "b2d49672", "live-cli": "b2d49672"}


def compressed_json(name):
    return json.loads(gzip.decompress((DATA / name).read_bytes()))


def original_rows(name):
    with gzip.open(DATA / name, "rt") as f:
        return [{k: int(v) if v.lstrip("-").isdigit() else v for k, v in row.items()}
                for row in csv.DictReader(f, delimiter="\t") if row["cohort"] in PORT]


@cache
def expected_sum(op, count):
    if op < 2:
        period = list(range(32))
    else:
        samples = 97 if op in (2, 4) else 1024
        planes = 2 if op >= 4 else 1
        period = [sum((i * 27 + i // 17 + p * 37) & 255 for p in range(planes))
                  for i in range(4 * samples)]
    times, tail = divmod(count, len(period))
    return times * sum(period) + sum(period[:tail])


def summarize(rows):
    summaries = []
    cases = dict.fromkeys((row["cohort"], row.get("operation", row.get("mode"))) for row in rows)
    for cohort, case in cases:
        selected = [row for row in rows if row["cohort"] == cohort and row.get("operation", row.get("mode")) == case]
        groups = {}
        for row in selected:
            groups.setdefault(row["pair"], {})[row["arm"]] = row
        if any(set(group) != set(ARMS) for group in groups.values()):
            raise ValueError(f"Incomplete stock/scalar/map group in {cohort}/{case}")
        cli = cohort == "live-cli"
        if cli:
            medians = {arm: statistics.median(g[arm]["wall_ns"] for g in groups.values()) / 1e6 for arm in ARMS}
        else:
            medians = {arm: statistics.median(g[arm]["wall_ns"] / g[arm]["iterations"]
                                               for g in groups.values()) for arm in ARMS}
        pairs = {}
        for control in ("stock", "scalar"):
            values = [g["map"]["wall_ns"] / g[control]["wall_ns"] for g in groups.values()]
            lower, _, upper = statistics.quantiles(values, method="inclusive")
            pairs["map/" + control] = [statistics.median(values), lower, upper]
        summaries.append(dict(source=PORT[cohort], case=case, unit="ms/CLI" if cli else "ns/exchange",
                              groups=len(groups), median=medians, paired=pairs))
    return summaries


def validate_resident(row, op):
    if row["warm_sum"] != expected_sum(op, 1024) or row["result_sum"] != expected_sum(op, row["iterations"]):
        raise ValueError(f"Unexpected FIFO values for {row['operation']}/{row['arm']}")


def recorded(args):
    rows = original_rows("resident.tsv.gz") + original_rows("cli.tsv.gz")
    for row in rows:
        if row["cohort"] == "live-cli":
            size = (262147 + 12 * 131071) * (4 if row["mode"] == "packed" else 8)
            if row["output_bytes"] != size:
                raise ValueError("Original aloop output extent changed")
        else:
            validate_resident(row, resident.CASES.index(row["operation"]))
    observed = summarize(rows)
    text = original_table(args.repo, directory(args.cache)).read_text()
    saved = {(r[0], r[1]): (r[2], list(map(float, r[3:]))) for r in list(csv.reader(text.splitlines(), delimiter="\t"))[1:]}
    for row in observed:
        unit, expected = saved[row["source"], row["case"]]
        values = [*[row["median"][arm] for arm in ARMS], *row["paired"]["map/stock"], *row["paired"]["map/scalar"]]
        if unit != row["unit"] or values != expected:
            raise ValueError(f"Original process observations differ from {row['source']}/{row['case']}")
    if len(rows) != 504 or len(saved) != len(observed) or any(r["groups"] != 12 for r in observed):
        raise ValueError("The recorded FIFO grid is incomplete.")
    return dict(source="original process observations", samples=rows, summary=observed)


def validate_products(products, cohorts, receipt):
    result = {}
    for cohort in cohorts:
        replies = {}
        for arm in ARMS:
            directory = products / cohort / arm
            model = json.loads(subprocess.check_output([directory / "model"], text=True))
            upstream = subprocess.check_output([directory / "upstream"])
            if model != receipt["public_model"][cohort]:
                raise ValueError(f"Public API model changed for {cohort}/{arm}")
            replies[arm] = upstream
        if len(set(replies.values())) != 1:
            raise ValueError(f"Upstream FIFO test output differs for {cohort}")
        result[cohort] = dict(public_model=receipt["public_model"][cohort], upstream_stdout_bytes=len(replies["stock"]))
    return result


def sample_resident(args, products, historical, pairs):
    selected = list(range(6)) if args.full else [0, 2]
    rows = []
    for cohort in COHORTS:
        label = "initial-map" if cohort == "initial" else "live-map"
        for pair in range(pairs):
            rotation = pair + args.rotation
            for step in range(len(selected)):
                op = selected[(rotation + step) % len(selected)]
                name = resident.CASES[op]
                count = historical["batches"][name] if args.full else 4096
                for order in range(3):
                    arm = ARMS[(rotation + op + order * (-1 if rotation & 1 else 1)) % 3]
                    exe = products / ("stock" if arm == "stock" else cohort + "/" + arm) / "calls"
                    row = dict(cohort=label, pair=pair, order=order, operation=name, arm=arm,
                               **resident.call(exe, op, count, args.cpu))
                    validate_resident(row, op)
                    rows.append(row)
    return rows


def cli_inputs(args, products, folder):
    if not args.full:
        command.FRAMES, command.LOOP_FRAMES, command.REPEATS = 4099, 733, 2
    source = folder / "stereo.s16le"
    oracles = command.output_oracles(source)
    programs = {arm: products / ("stock" if arm == "stock" else "corrected/" + arm) / "ffmpeg" for arm in ARMS}
    for mode, expected in oracles.items():
        for arm, exe in programs.items():
            actual = subprocess.check_output(command.arguments(exe, source, mode, ["pipe:1"]))
            if actual != expected:
                raise ValueError(f"Complete {mode} output differs for {arm}")
    return source, oracles, programs


def sample_cli(args, fixture, pairs):
    source, oracles, programs = fixture
    rows = []
    for pair in range(pairs):
        rotation = pair + args.rotation
        for step in range(2):
            mode = command.MODES[(step + rotation) % 2]
            for order in range(3):
                arm = ARMS[(rotation + step + order * (-1 if rotation & 1 else 1)) % 3]
                row = command.measured(programs[arm], source, mode, args.cpu, len(oracles[mode]), pair, order)
                rows.append(dict(cohort="live-cli", arm=arm, **row))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("resident", "cli", "recorded"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-avfifo-copy-map")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--rotation", type=int, default=0)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    base = directory(args.cache)
    folder = (args.artifacts or base / ("observations-" + args.mode)).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    if args.mode == "recorded":
        result = recorded(args)
    else:
        products = base / "products"
        if not products.is_dir():
            subprocess.run([sys.executable, HERE / "prepare.py", "--repo", args.repo, "--cache", args.cache], check=True)
        if args.cpu is None:
            args.cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {args.cpu})
        sibling = sibling_ticks.sibling_of(args.cpu)
        receipt = json.loads((products / "products.json").read_text())
        scopes = COHORTS if args.mode == "resident" else ("corrected",)
        qualification = validate_products(products, scopes, receipt)
        fixture = cli_inputs(args, products, folder) if args.mode == "cli" else None
        pairs = 12 if args.full else 3
        if fixture:
            qualification["complete_output_bytes_per_arm"] = {name: len(value) for name, value in fixture[1].items()}
        historical = compressed_json("linux.json.gz")
        before = sibling_ticks.sample(sibling)
        rows = sample_cli(args, fixture, pairs) if fixture else sample_resident(args, products, historical, pairs)
        after = sibling_ticks.sample(sibling)
        result = dict(source="fresh registered source-built products", full=args.full, rotation=args.rotation,
                      cpu=args.cpu, sibling=sibling_ticks.delta(sibling, before, after), qualification=qualification,
                      samples=rows, summary=summarize(rows))
    (folder / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{args.mode}: {len(result['samples'])} process intervals across {len(result['summary'])} cells")


if __name__ == "__main__":
    main()
