#!/usr/bin/env python3
"""Reissue the original failure-policy and temporary-word compiler products."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[3]
ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
sys.path.insert(0, str(TOOLS))
from benchmarks.build import lake_for
from benchmarks.studies.surface.history_source import historical_view, prepare_core_tools

SCOPE = {"before": ("b298066ed5a0fe0842e4b2b4a34228be1e788b54", "d61a54e0ef7e6f942782f26a5f4638fe6cc5d83e"),
         "after": ("a3b9f571d5012f60752f3c16c36964019156a130", "a3b9f571d5012f60752f3c16c36964019156a130")}
TEMP = {"before": ("11389f2371b9551956cd28e723e75594d049bced", "normal"),
        "after": ("ceb812f2f6eacc41721d0e1a69d0571bf23818ad", "temporary")}
NUMERIC = ("core_lines", "generated_c_bytes", "fixture_elf_bytes", "fixture_text_bytes")


def check_scope(rows, record):
    original = {(v["subject"], v["strategy"]): v for v in record["artifacts"]}
    comparisons = []
    for row in rows:
        old = original[(row["subject"], row["strategy"])]
        matches = {key: row[key] == old[key] for key in (*NUMERIC, "scope_expansion")}
        for codec, counts in row.get("canonical_tokens", {}).items():
            form = next(v for v in record["tokenizers"][codec]["forms"] if v["form"] == row["subject"])
            matches[codec] = all(counts[arm] == form["canonical_" + arm] for arm in ("surface", "core"))
        comparisons.append(dict(subject=row["subject"], strategy=row["strategy"], fields=matches))
    return comparisons


def check_temporary(rows, phase, archived):
    original = {(v["subject"], v["strategy"]): v for v in archived if v["stage"] == phase}
    comparisons = []
    for row in rows:
        key = (row["subject"], row["strategy"])
        if key in original:
            old = original[key]
            text = int(next(line.split()[1] for line in old["size_stdout"].splitlines()
                            if line.split() and line.split()[0] == ".text"))
            fields = {"generated_c_bytes": row["generated_c_bytes"] == old["c_bytes"],
                      "fixture_elf_bytes": row["fixture_elf_bytes"] == old["file_bytes"],
                      "fixture_text_bytes": row["fixture_text_bytes"] == text,
                      "entry_symbol": row["entry_symbol"] == old["entry_symbol"]}
        else:
            text = {"manual-replace": 4393, "manual-keep": 4409}[row["subject"]]
            fields = {"handwritten_text_in_original_table": row["fixture_text_bytes"] == text}
        comparisons.append(dict(subject=key[0], strategy=key[1], fields=fields))
    return comparisons


def complete_scope(args, phase, qualified_view, observer, out, env):
    products = args.qualified / phase if args.qualified else out / "qualification"
    if not args.qualified:
        subprocess.run([sys.executable, qualified_view / "surface/tests/resources/failure-scope/check.py",
                        "--artifacts", products, "--lake", args.lake, "--core-tools-built-from", SCOPE[phase][0]],
                       cwd=qualified_view, env=env, check=True, stdout=sys.stderr)
    report = out / "account.json"
    subprocess.run([sys.executable, observer / "surface/tests/resources/failure-scope/measure.py",
                    "--artifacts", products, "--report", report], cwd=observer, env=env, check=True, stdout=sys.stderr)
    measured = json.loads(report.read_text())
    receipts = json.loads((products / "report.json").read_text())
    return measured, {k: receipts[k] for k in ("status", "source_revision", "native_observations", "reference_observations")}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=("scope", "temporary"))
    p.add_argument("--original", action="store_true", help="measure every original product and source account")
    p.add_argument("--sources", type=Path, help="prepared clean Git views named by eight-character revision")
    p.add_argument("--qualified", type=Path, help="reuse complete original scope check products under before/ and after/")
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/failure-policy-compilers")
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--clang", default=shutil.which("clang-18") or "clang")
    p.add_argument("--lake")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    args.lake = lake_for(ROOT / "core", args.lake)
    args.clang = os.path.abspath(shutil.which(args.clang) or args.clang)
    pins = SCOPE if args.study == "scope" else TEMP
    with ExitStack() as stack:
        out = args.artifacts.resolve() if args.artifacts else Path(stack.enter_context(TemporaryDirectory(prefix="vive-policy-")))
        out.mkdir(parents=True, exist_ok=True)
        shim = out / "tools"
        shim.mkdir(exist_ok=True)
        program = shim / "clang-18"
        program.write_text("#!/bin/sh\nexec " + shlex.quote(args.clang) + ' "$@"\n')
        program.chmod(0o755)
        env = os.environ | {"PATH": str(shim) + ":" + str(Path(args.lake).parent) + ":" + os.environ["PATH"]}
        results = {}
        for phase, (source, recipe) in pins.items():
            observer_revision = recipe if args.study == "scope" else source
            view = stack.enter_context(historical_view(ROOT, observer_revision, ("core", "surface"), args.sources))
            dest = out / phase
            dest.mkdir(exist_ok=True)
            if args.study == "scope":
                original = json.loads((ROOT / "docs/research/results" / ("failure-scope-costs-" + phase + ".json")).read_text())
            if args.study == "scope" and args.original:
                qual = view if source == observer_revision else stack.enter_context(
                    historical_view(ROOT, source, ("core", "surface"), args.sources))
                if not args.qualified:
                    prepare_core_tools(ROOT, qual, source, args.cache, args.lake, args.jobs)
                full, receipt = complete_scope(args, phase, qual, view, dest, env)
                results[phase] = dict(account=full, qualification=receipt,
                                      tokens_match_original=full["tokenizers"] == original["tokenizers"],
                                      archive_matches=check_scope(full["artifacts"], original))
            else:
                prepare_core_tools(ROOT, view, source, args.cache, args.lake, args.jobs)
                mode = "scope" if args.study == "scope" else recipe
                argv = [sys.executable, HERE / "product.py", view, dest, "--mode", mode,
                        "--lake", args.lake, "--clang", args.clang]
                if args.original:
                    argv.append("--original")
                rows = json.loads(subprocess.check_output(argv, env=env))
                if args.study == "scope":
                    matches = check_scope(rows, original)
                else:
                    archived = json.loads((ROOT / "docs/research/results/temporary-words/measurements.json").read_text())
                    matches = check_temporary(rows, phase, archived["artifacts"])
                results[phase] = dict(products=rows, archive_matches=matches)
        print(json.dumps({"study": args.study, "original": args.original, "source_revisions": pins,
                          "compiler": subprocess.check_output([args.clang, "--version"], text=True).splitlines()[0],
                          "editions": results}, indent=2))


if __name__ == "__main__":
    main()
