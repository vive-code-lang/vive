#!/usr/bin/env python3
"""Measure the actual emitted Core, C and O2 failure-policy products before and after terminal drops."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[3]
ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
sys.path.insert(0, str(TOOLS))
from benchmarks.build import lake_for
from benchmarks.studies.defradb.fifo_build import git_archive

REVISIONS = {"before": "11bdac21b8a6ffd50438cacf419f456265acde77",
             "after": "33c16de9bc9e6cf59baefa7cc3d403d719dc80b7"}


def prepared(args, revision):
    tree = (args.sources or args.cache) / revision[:8]
    if not (tree / "surface/vive").is_file():
        git_archive(ROOT, revision, tree, "core", "surface")
    core = tree / "core"
    if not all((core / ".lake/build/bin" / tool).is_file() for tool in ("nativeC", "declarations")):
        lake = lake_for(ROOT / "core", args.lake)
        subprocess.run([lake, "build", "nativeC", "declarations"], cwd=core, check=True, stdout=sys.stderr,
                       env=os.environ | {"LEAN_NUM_THREADS": str(args.jobs)})
    return tree


def measure(args, out):
    saved = json.loads((ROOT / "docs/research/results/terminal-scalar-drops/sizes.json").read_text())
    expected = {row["policy"]: row["artifacts"] for row in saved["rows"]}
    cohorts = {}
    for edition, revision in REVISIONS.items():
        tree = prepared(args, revision)
        argv = [sys.executable, "-I", "-S", HERE / "product.py", tree, edition, out / edition,
                "--clang", args.clang]
        if args.original:
            argv.append("--original")
        rows = json.loads(subprocess.check_output(argv))
        for name, row in rows.items():
            original = expected[name][edition]
            row["archived_bytes"] = {k: original[k] for k in ("core_bytes", "c_bytes", "text_bytes", "file_bytes")}
            row["matches_archived"] = {k: row[k] == value for k, value in row["archived_bytes"].items()}
        cohorts[edition] = rows
    equal = {}
    for name in expected:
        leaf = Path("native") / ("explicit-" + name + "-inline-original") / "O2.text"
        equal[name] = (out / "before" / leaf).read_bytes() == (out / "after" / leaf).read_bytes()
    return dict(study="surface-terminal-drop-artifacts", revisions=REVISIONS, original=args.original,
                compiler=subprocess.check_output([args.clang, "--version"], text=True).splitlines()[0],
                cohorts=cohorts, equal_before_after_machine_text=equal)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--original", action="store_true", help="execute every original-provider policy history")
    p.add_argument("--sources", type=Path, help="prepared historical trees named by eight-character revision")
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/terminal-drops")
    p.add_argument("--artifacts", type=Path, help="retain the original source, checked graph, C, ELF and observations")
    p.add_argument("--clang", default="clang-18")
    p.add_argument("--lake")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    context = nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix="vive-terminal-drops-")
    with context as path:
        out = Path(path).resolve()
        out.mkdir(parents=True, exist_ok=True)
        print(json.dumps(measure(args, out), indent=2))


if __name__ == "__main__":
    main()
