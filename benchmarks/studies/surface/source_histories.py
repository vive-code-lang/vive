#!/usr/bin/env python3
"""Recount the original authored source, dependencies and receiver inventory for each Surface experiment."""
import argparse
from contextlib import nullcontext
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(TOOLS))
from benchmarks.tokenizer import python_command, select_environment
from benchmarks.studies.surface.history_source import historical_view
from benchmarks.studies.surface.source_tokenizer import count_documents

ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
RESULTS = Path("docs/spec/results")
SOURCE = "surface/authoring/resources/"
OPERATIONS = "surface/authoring/operations/"
CHECKS = "surface/tests/collections/"
DIRECTORIES = ("surface", "docs/spec/results", "docs/research/results", "core/std", "core/bench/resource",
               "core/design/protocol-obligations/regolith", "scripts")


@dataclass(frozen=True)
class Account:
    name: str
    record: str
    revision: str
    program: str | None
    arguments: tuple[str, ...] = ()


OWNER = ("--surface-report", "docs/spec/results/surface-owners.json#merged_core_replay/runs/current-clang",
         "--core-report", "docs/spec/results/surface-owner-control.json")
DIRECT = ("--direct-report", "docs/spec/results/surface-owner-direct.json#runs/direct-clang")
POLICY = ("--policy-report", "docs/spec/results/surface-parameters.json#post_merge_replay/runs/parameters-current-owned")
ACCOUNTS = {
    "ownership": (
        Account("wrapped", "surface-owner-source", "71aff33e4", SOURCE + "count.py", OWNER),
        Account("direct", "surface-owner-direct-source", "a556ccf6b", SOURCE + "count.py", OWNER + DIRECT),
        Account("policy", "surface-owner-policy-source", "0fde782ad", SOURCE + "count.py", OWNER + DIRECT + POLICY),
        Account("helpers", "surface-owner-helper-source", "779367cea", SOURCE + "helpers.py"),
        Account("retained", "surface-retained-source", "7a3ab72bf", SOURCE + "transitions.py"),
        Account("scoped", "surface-scope-screen", "361a96025", None),
        Account("partitions", "surface-nested-source-partitions", "04d9963a5", SOURCE + "partitions.py"),
    ),
    "collections": (
        Account("vector", "surface-vector-counts", "3608d1240", CHECKS + "vector/count.py"),
        Account("instances", "surface-collection-instance-counts", "894a98d9c", CHECKS + "direct/count.py"),
        Account("opaque", "surface-opaque-resource-source", "4baa584f5", CHECKS + "opaque/count.py"),
        Account("reuse", "surface-resource-reuse-source", "8d13e1164", CHECKS + "opaque/accounting/count.py"),
    ),
    "operations": (
        Account("forwarding", "surface-operation-forwarding-counts", "99ac8a076", OPERATIONS + "count.py",
                ("--surface-report", "docs/spec/results/surface-operation-forwarding-runtime.json")),
        Account("body", "surface-operation-body-counts", "dc3dc5968", OPERATIONS + "composition_count.py"),
        Account("continuation", "surface-operation-continuation-counts", "3fea5f5fd",
                OPERATIONS + "composition_count.py", ("--continuation",)),
    ),
}
DEFAULT = {"ownership": "policy", "collections": "vector", "operations": "forwarding"}
STUDIES = {"ownership": "surface-ownership-source-histories", "collections": "surface-collection-source-closures",
           "operations": "surface-operation-source-histories"}


def sketches(tree, source_paths):
    return count_documents({name: [(tree / path).read_text()] for name, path in source_paths.items()})


def original_arguments(arguments, tree, directory):
    # Published custody records retain the original compiler runs together.
    result = []
    for value in arguments:
        path, separator, keys = value.partition("#")
        if separator:
            record = json.loads((tree / path).read_text())
            for key in keys.split("/"):
                record = record[key]
            source = directory / (Path(path).stem + "-" + keys.rsplit("/", 1)[-1] + ".json")
            source.write_text(json.dumps(record) + "\n")
            result.append(str(source))
        else:
            result.append(value)
    return result


def recount(account, directory, sources):
    record_path = RESULTS / (account.record + ".json")
    retained = json.loads((ROOT / record_path).read_text())
    revision = subprocess.check_output(["git", "-C", ROOT, "rev-parse", account.revision], text=True).strip()
    with historical_view(ROOT, revision, DIRECTORIES, sources) as tree:
        if account.program is None:
            counts = sketches(tree, retained["source_paths"])
        else:
            report = directory / (account.name + ".json")
            subprocess.run([*python_command(), tree / account.program, *original_arguments(account.arguments, tree, directory),
                            "--output", report],
                           cwd=tree, stdout=subprocess.DEVNULL, check=True)
            counts = json.loads(report.read_text())["counts"]
    if counts != retained["counts"]:
        raise ValueError(f"The measured token inventory differs from {record_path}")
    return dict(source=revision, original_record=str(record_path), program=account.program,
                arguments=account.arguments, counts=counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=ACCOUNTS)
    parser.add_argument("--case", action="append", help="select one named historical treatment, repeatable")
    parser.add_argument("--original", action="store_true", help="all source editions in the family")
    parser.add_argument("--sources", type=Path, help="prepared public worktrees named by eight-character revision")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--tokenizer-env", type=Path, default=os.environ.get("VIVE_BENCH_TOKEN_ENV"))
    args = parser.parse_args()
    select_environment(args.tokenizer_env)
    selected = args.case or ([] if args.original else [DEFAULT[args.family]])
    accounts = [a for a in ACCOUNTS[args.family] if not selected or a.name in selected]
    if selected and set(selected) != {a.name for a in accounts}:
        parser.error("unknown source treatment for the selected family")
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix="vive-source-cost-")) as out:
        directory = Path(out).resolve()
        directory.mkdir(parents=True, exist_ok=True)
        rows = {a.name: recount(a, directory, args.sources) for a in accounts}
        result = dict(study=STUDIES[args.family], tiktoken="0.12.0", accounts=rows)
        (directory / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
