#!/usr/bin/env python3
"""Recount the original checked-source and dependency-context inventories."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(TOOLS))
from benchmarks.studies.surface.history_source import historical_view

ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
SCRIPTS = {"nested": "surface/authoring/resources/nested/count.py",
           "outcomes": "surface/authoring/modules/outcome-reuse/count.py"}
EDITIONS = {
    "nested": [("reviewed", "surface-nested-reproducible-counts", ("--inferred", "--compact-core")),
               ("factored", "surface-nested-helper-counts", ("--inferred", "--compact-core", "--helper-core"))],
    "outcomes": [("four-arm", "surface-outcome-reuse-counts", ()),
                 ("selected", "surface-outcome-reuse-selected-counts",
                  ("--selected-evidence", "docs/spec/results/surface-outcome-reuse-selected.json"))],
}
FIELDS = {"nested": ("source_paths", "counts"),
          "outcomes": ("source_counts", "context_counts", "exchanges", "dependency_changes")}
STUDIES = {"nested": "surface-nested-cleanup-source", "outcomes": "surface-module-outcome-context"}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("account", choices=SCRIPTS)
    p.add_argument("--original", action="store_true", help="also recount the preceding complete account")
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--sources", type=Path, help="prepared clean Git views named by eight-character revision")
    args = p.parse_args()
    editions = EDITIONS[args.account]
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix="vive-source-account-")) as tmp:
        directory = Path(tmp).resolve()
        directory.mkdir(exist_ok=True, parents=True)
        rows = {}
        for name, file, flags in (editions if args.original else editions[-1:]):
            report = directory / (name + ".json")
            recorded = Path("docs/spec/results") / (file + ".json")
            original = json.loads((ROOT / recorded).read_text())
            revision = original["counting_provenance"]["commit"]
            with historical_view(ROOT, revision, ("surface", "docs/spec/results", "scripts"), args.sources) as tree:
                subprocess.run([sys.executable, tree / SCRIPTS[args.account], *flags, "--output", report],
                               cwd=tree, check=True, stdout=subprocess.DEVNULL)
            result = json.loads(report.read_text())
            fields = FIELDS[args.account]
            row = {key: result[key] for key in fields}
            row.update(counting_provenance=result["counting_provenance"], archived_account=str(recorded),
                       matches_original=all(result[k] == original[k] for k in fields))
            if args.account == "nested":
                row.update(tiktoken=result["tiktoken"], case_ids=result["case_ids"], original_git_base=original["git_base"])
            else:
                row.update(tokenizer=result["tokenizer"], execution_source=result["execution_source"],
                           core_tools_built_from=result["core_tools_built_from"])
            rows[name] = row
        print(json.dumps({"study": STUDIES[args.account], "editions": rows}, indent=2))


if __name__ == "__main__":
    main()
