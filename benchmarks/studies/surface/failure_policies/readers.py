#!/usr/bin/env python3
"""Replay the two original linked reader-loop footprint experiments."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[3]
ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", TOOLS)).resolve()
sys.path.insert(0, str(TOOLS))
from benchmarks.build import lake_for
from benchmarks.studies.surface.history_source import historical_view, prepare_core_tools

LOOPS = Path("surface/tests/resources/failure-scope/loops")
REPORTS = Path("docs/research/results/module-failure-loops")
RECORD = {"cleanup": REPORTS / "size-before.json", "sharing": REPORTS / "terminal-sharing/size.json"}


class Variant(NamedTuple):
    name: str
    source: str
    issuer: str
    flags: tuple[str, ...]


def variants(study, recorded, original):
    if study == "cleanup":
        arms = recorded["artifact_sources"]
        return [Variant(n, arms[n]["source"], arms[n]["core_tools"], flags)
                for n, flags in (("explicit", ()), ("scope", ("--experimental-scope",)))]
    scope = ("--experimental-scope",)
    sharing = (*scope, "--share-terminals")
    editions = [("explicit", ()), ("original", scope), ("shared", sharing)]
    if original:
        editions.extend((name, (*sharing, "--source-suite", suite)) for name, suite in
                        (("malformed", "malformed-cleanup"), ("wrong-break", "wrong-break")))
        for name, flags in (("original", scope), ("shared", sharing)):
            editions.extend((name + "-" + suffix, (*flags, "--source-suite", "terminal-" + suffix))
                            for suffix in ("narrow", "shadow", "nested"))
    return [Variant(n, recorded["qualification_source"], recorded["core_tools_built_from"], flags)
            for n, flags in editions]


def source_account(products):
    counts = {(arm, row["policy"]): row["source_tokens"] for arm, rows in products.items() for row in rows}
    result = []
    for policy in ("keep", "replace"):
        for codec in ("o200k_base", "cl100k_base"):
            explicit, scope = (counts[(arm, policy)][codec] for arm in ("explicit", "scope"))
            if explicit["fixture"] != scope["fixture"]:
                raise ValueError("The two historical controls use different common fixtures")
            shared = explicit["fixture"]
            result.append(dict(policy=policy, encoding=codec, scope=scope["client"], explicit=explicit["client"],
                               common_fixture=shared, scope_with_fixture=scope["client"] + shared,
                               explicit_with_fixture=explicit["client"] + shared))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=RECORD)
    p.add_argument("--original", action="store_true", help="qualify all source, reference and native histories and measure every linked product")
    p.add_argument("--qualified", type=Path, help="reobserve complete original per-variant qualification directories")
    p.add_argument("--sources", type=Path, help="prepared clean Git views named by eight-character revision")
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/failure-policy-compilers")
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--clang", default=shutil.which("clang-18") or "clang")
    p.add_argument("--lake")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    cc = os.path.abspath(shutil.which(args.clang) or args.clang)
    lake = lake_for(ROOT / "core", args.lake)
    recorded = json.loads((ROOT / RECORD[args.study]).read_text())
    cases = variants(args.study, recorded, args.original)
    with ExitStack() as stack:
        out = args.artifacts.resolve() if args.artifacts else Path(stack.enter_context(TemporaryDirectory(prefix="vive-reader-costs-")))
        out.mkdir(parents=True, exist_ok=True)
        shim = out / "tools/clang-18"
        shim.parent.mkdir(exist_ok=True)
        shim.write_text("#!/bin/sh\nexec " + shlex.quote(cc) + ' "$@"\n')
        shim.chmod(0o755)
        env = os.environ | {"PATH": str(shim.parent) + ":" + str(Path(lake).parent) + ":" + os.environ["PATH"]}
        pins = {v.source: v.issuer for v in cases}
        views = {pin: stack.enter_context(historical_view(ROOT, pin, ("core", "surface"), args.sources)) for pin in pins}
        if not args.original or not args.qualified:
            for pin, issuer in pins.items():
                prepare_core_tools(ROOT, views[pin], issuer, args.cache, lake, args.jobs)
        observation = {"source_revision": recorded["source_revision"], "compiler": subprocess.check_output([cc, "--version"], text=True).splitlines()[0]}
        if args.original:
            products = args.qualified.resolve() if args.qualified else out / "qualification"
            def qualify(v):
                tree = views[v.source]
                if not args.qualified:
                    with (out / (v.name + ".log")).open("w") as log:
                        subprocess.run([sys.executable, tree / LOOPS / "controls.py", "--lake", lake,
                                        "--core-tools-built-from", v.issuer, "--artifacts", products / v.name,
                                        "--cc", "clang-18", *v.flags], cwd=tree, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
                receipt = json.loads((products / v.name / "report.json").read_text())
                return {k: receipt[k] for k in ("source_revision", "core_tools_built_from", "status", "reference_observations", "native_observations")}
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                observation["qualification"] = dict(zip((v.name for v in cases), pool.map(qualify, cases)))
            observer = stack.enter_context(historical_view(ROOT, recorded["source_revision"], ("surface",), args.sources))
            report = out / "account.json"
            if args.study == "cleanup":
                command = [observer / LOOPS / "measure.py", "--explicit-artifacts", products / "explicit",
                           "--scope-artifacts", products / "scope", "--report", report]
            else:
                command = [observer / LOOPS / "terminal-sharing/measure.py", "--artifacts-root", products, "--report", report]
            subprocess.run([sys.executable, *command], cwd=observer, env=env, check=True, stdout=sys.stderr)
            actual = json.loads(report.read_text())
            fields = ("native", "source_tokens") if args.study == "cleanup" else ("native", "size_gate")
            observation.update({k: actual[k] for k in fields})
            observation["archive_matches"] = {k: actual[k] == recorded[k] for k in fields}
        else:
            cells = {(r["policy"], r["strategy"], r["entry"]): r for r in recorded["native"]}
            observations = {}
            for v in cases:
                result = json.loads(subprocess.check_output([sys.executable, HERE / "reader_product.py", views[v.source],
                                    out / v.name, v.name, "--clang", cc, "--lake", lake,
                                    *(["--source-tokens"] if args.study == "cleanup" else [])], env=env))
                for r in result:
                    expected = cells[(r["policy"], r["strategy"], r["entry"])][v.name]
                    r["matches_original"] = {k: val == expected[k] for k, val in r["product"].items()}
                observations[v.name] = result
            observation["products"] = observations
            if args.study == "cleanup":
                observation["source_tokens"] = source_account(observations)
                observation["tokens_match_original"] = observation["source_tokens"] == recorded["source_tokens"]
        print(json.dumps({"study": args.study, "original": args.original, **observation}, indent=2))


if __name__ == "__main__":
    main()
