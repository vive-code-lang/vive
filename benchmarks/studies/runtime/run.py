#!/usr/bin/env python3
"""Run one historical runtime study with a compiled Core checkout."""
import argparse
from functools import partial
import json
import os
from pathlib import Path
import platform
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from abi import borrow, cleanup, descriptor_choices, footprint, foreign_buffers, handoff_sizes, scalar_inputs, sparse
from allocations import choice, set_heap
from batch import batch, host_events
from collection_counters import deque_growth_heap, fifo_heap, hash_lifecycle_heap, map_entry_heap, owned_heap, owned_profile
from common import Native, ROOT
from profiles import boxed, handoff
from traversal_counters import STUDIES as TRAVERSAL_STUDIES
from programs import collections, walk

STUDIES = {
    "borrow": borrow,
    "boxed-instructions": boxed,
    "channels": partial(footprint, study="channels"),
    "choice-allocation": partial(choice, mode="allocation"),
    "choice-scalar": partial(choice, mode="scalar"),
    "cleanup": cleanup,
    "collections": collections,
    "descriptor-choice": descriptor_choices,
    "foreign": partial(footprint, study="foreign"),
    "foreign-buffers": foreign_buffers,
    "handoff": handoff,
    "hash-drain-heap": partial(hash_lifecycle_heap, family="hash-drain"),
    "hash-resize-heap": partial(hash_lifecycle_heap, family="hash-resize"),
    "hash-storage-heap": partial(hash_lifecycle_heap, family="hash-storage"),
    "handoff-size": handoff_sizes,
    "host": partial(batch, kind="host"),
    "host-events": host_events,
    "deque-growth-heap": deque_growth_heap,
    "fifo-heap": fifo_heap,
    "map-entry-heap": map_entry_heap,
    "owned-collection-heap": owned_heap,
    "owned-collection-profile": owned_profile,
    "pipeline": partial(batch, kind="pipeline"),
    "resources": partial(footprint, study="resources"),
    "scalar-inputs": scalar_inputs,
    "set-heap": set_heap,
    "sparse-move": sparse,
    "walk": walk,
    **TRAVERSAL_STUDIES,
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("study", choices=STUDIES)
    cli.add_argument("--core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")),
                     help="Core checkout containing its matched .lake/build/bin and runtime/")
    cli.add_argument("--cc", default=os.getenv("CC", "clang"))
    cli.add_argument("--cxx", default=os.getenv("CXX", "clang++"))
    cli.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    cli.add_argument("--lean", default=os.getenv("LEAN", "lean"))
    cli.add_argument("--out", type=Path, help="keep generated source, binaries, commands and JSON here")
    if sys.argv[1:2] in (["host"], ["pipeline"]):
        cli.add_argument("--batch-products", type=Path, default=os.getenv("VIVE_BATCH_PRODUCTS"),
                         help="rerun the complete index and physical sizes from a matched host or pipeline build")
    if sys.argv[1:2] == ["handoff"]:
        cli.add_argument("--handoff-cohort", choices=("languages", "provider", "all", "every"), default="all")
        cli.add_argument("--swap-handoff-branches", action="store_true",
                         help="exchange the two checked parallel operands to measure worker placement")
        cli.add_argument("--full-handoff", action="store_true", help="use all original shuffled permutation blocks")
        cli.add_argument("--handoff-calls", type=int, help="complete scored calls per child (4 quick, 128 full)")
    args = cli.parse_args()
    if args.study in {"boxed-instructions", "choice-allocation", "choice-scalar", "cleanup"} and not shutil.which(args.lean):
        sys.path.insert(0, str(ROOT))
        from benchmarks.build import lake_for
        args.lean = str(Path(lake_for(args.core, None)).with_name("lean"))
    with tempfile.TemporaryDirectory(prefix="vive-runtime-study-") as tmp:
        out = (args.out or Path(tmp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        b = Native(args.core.resolve(), out, args)
        try:
            rows = STUDIES[args.study](b)
            result = dict(study=args.study, platform=platform.platform(), machine=platform.machine(),
                          revision=b.run(["git", "-C", b.core, "rev-parse", "HEAD"]).stdout.strip(),
                          suite_revision=b.run(["git", "-C", ROOT, "rev-parse", "HEAD"]).stdout.strip(),
                          toolchains={name: b.run([tool, "--version"]).stdout.splitlines()[0]
                                      for name, tool in [("clang", b.cc), ("clang++", b.cxx), ("rust", b.rust)] if shutil.which(tool)},
                          rows=rows)
            if args.study == "handoff":
                from benchmarks.studies.core.channel_handoff.schedule import paired
                result["paired"] = paired(rows)
                result["parallel_operands"] = "receiver | sender" if args.swap_handoff_branches else "sender | receiver"
        finally:
            if args.out:
                (out / "commands.json").write_text(json.dumps(b.commands, indent=2) + "\n")
        if args.out:
            (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
