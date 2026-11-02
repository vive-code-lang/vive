#!/usr/bin/env python3
"""Fast replays of the experiments that predate or sit outside Core native codegen."""

import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.research import arithmetic, backptr_export, bend, forms, layout, paired, pcm_exports, private_names, reference, schedule
from benchmarks.measure import host
from benchmarks.tokenizer import select_environment
from benchmarks.studies.research import scalar_inputs

STUDIES = {
    "native-arithmetic": arithmetic.native,
    "wasm-arithmetic": arithmetic.wasm,
    "domain-artifacts": arithmetic.domain_artifacts,
    "domain-widths": layout.widths,
    "layout-fold": layout.folds,
    "layout-proof": layout.proof,
    "query-cache": schedule.run,
    "reference-calls": reference.calls,
    "reference-dispose": reference.disposer,
    "scalar-input-compile": reference.scalar_inputs,
    "scalar-input-tokens": scalar_inputs.run,
    "word-or-form": forms.word_or,
    "fork-protocol-size": forms.fork_protocol,
    "private-proc-compile": private_names.run,
    "backptr-export": backptr_export.run,
    "pcm-layout-exports": pcm_exports.run,
    "bend-erasure": bend.run,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=STUDIES)
    parser.add_argument("--python-env", type=Path, default=os.getenv("VIVE_BENCH_RESEARCH_ENV"),
                        help="environment containing tiktoken or z3-solver for the selected study")
    parser.add_argument("--artifacts", type=Path, help="retain emitted sources, binaries and report.json here")
    parser.add_argument("--samples", type=int, default=3, help="interleaved samples per implementation")
    parser.add_argument("--check-only", action="store_true", help="use 32 input rows, 2 layouts and one smoke sample")
    parser.add_argument("--rows", type=int, default=2048, help="records, loop iterations or reference host calls")
    parser.add_argument("--layouts", type=int, default=8, help="largest specialized layout family")
    parser.add_argument("--core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")),
                        help="Core directory with compiled nativeC modules")
    parser.add_argument("--before-core", type=Path, help="alternate compiled Core to compare in balanced pairs")
    parser.add_argument("--lake", help="Lake executable used to build the selected Core checkout")
    parser.add_argument("--bend-checkout", type=Path, help="Bend checkout pinned in experiments/bend-study")
    parser.add_argument("--emit-only", action="store_true", help="write portable fork protocol C units for a target worker")
    parser.add_argument("--fork-units", type=Path, help="use the directory produced by fork-protocol-size --emit-only")
    args = parser.parse_args()
    select_environment(args.python_env)
    if args.check_only:
        args.samples, args.rows, args.layouts = 1, 32, 2
    if min(args.samples, args.rows, args.layouts) < 1:
        parser.error("samples, rows and layouts must be positive")
    paired_studies = {"reference-calls", "reference-dispose", "scalar-input-compile", "private-proc-compile"}
    if args.before_core and args.study not in paired_studies | {"backptr-export", "pcm-layout-exports"}:
        parser.error("--before-core applies to the compiled Core reference and emission studies")
    if (args.emit_only or args.fork_units) and args.study != "fork-protocol-size":
        parser.error("--emit-only and --fork-units apply to the fork protocol study")
    if args.emit_only and (not args.artifacts or args.fork_units):
        parser.error("--emit-only requires --artifacts and generates fresh units")
    needs_elf = args.study in {"native-arithmetic", "layout-fold"} or (
        args.study == "fork-protocol-size" and not args.check_only and not args.emit_only)
    if needs_elf and (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        parser.error("this study targets x86-64 Linux ELF; run it on an x86-64 Linux host")
    if (args.study == "domain-artifacts" or (args.study == "bend-erasure" and not args.check_only)) and platform.system() != "Linux":
        parser.error("run this ELF artifact study on a Linux host")
    with tempfile.TemporaryDirectory(prefix="vive-research-bench-") as tmp:
        out = args.artifacts.resolve() if args.artifacts else Path(tmp)
        out.mkdir(parents=True, exist_ok=True)
        compilers = ("clang", "clang++", "rustc", "node") if args.study in {
            "native-arithmetic", "wasm-arithmetic", "domain-artifacts", "layout-fold", "bend-erasure",
            "word-or-form", "fork-protocol-size"} else ()
        versions = {tool: subprocess.check_output([exe, "--version"], text=True).splitlines()[0]
                    for tool in compilers if (exe := shutil.which(tool))}
        report = dict(study=args.study, platform=platform.platform(), machine=platform.machine(),
                      host=host(None),
                      python=platform.python_version(), tool_versions=versions, check_only=args.check_only,
                      suite_revision=subprocess.check_output(["git", "-C", ROOT, "rev-parse", "HEAD"], text=True).strip(),
                      result=(paired.run if args.before_core and args.study in paired_studies else STUDIES[args.study])(out, args))
        text = json.dumps(report, indent=2)
        if args.artifacts:
            (out / "report.json").write_text(text + "\n")
        print(text)


if __name__ == "__main__":
    main()
