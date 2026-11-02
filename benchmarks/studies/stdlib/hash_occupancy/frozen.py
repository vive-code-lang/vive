"""Compare prepared hash operations across both frozen issuers, Clang++ and Rust."""

import argparse
from collections import defaultdict
import fcntl
import json
import math
import os
from pathlib import Path
import random
import statistics

from clock import observe
from frozen_products import INPUTS, build
from prepare import ROOT, data, put


ARMS = ("before", "after", "cpp", "rust")


def measure(arm, calls, frames, sibling):
    return observe(arm["exe"], frames / arm["input"], frames / arm["expected"],
                   calls, arm["bytes"], sibling)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_HASH_HISTORY_CACHE", ROOT / ".research-cache/hash-occupancy")))
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)
    parser.add_argument("--library", choices=("historical", "shipping"), default="historical",
                        help="hold the original library fixed, or use the shipping library for membership and edit")
    parser.add_argument("--before-stdlib", type=Path, help="pinned b5df8260c stdlib for a portable compiler bundle")
    parser.add_argument("--after-stdlib", type=Path, help="pinned c6014b6e7 stdlib for a portable compiler bundle")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--products", type=Path, help="reuse a prepared four-arm manifest")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--kind", choices=tuple(INPUTS), default="miss32")
    parser.add_argument("--shape")
    parser.add_argument("--layout", choices=("driver-first", "adapter-first"))
    parser.add_argument("--blocks", type=int, default=4)
    parser.add_argument("--target-ms", type=float, default=1)
    parser.add_argument("--seed", type=int, default=902941)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.blocks < 1 or args.target_ms <= 0:
        parser.error("blocks and target-ms must be positive")
    args.cache = args.cache.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    args.issuer_root = None
    supported = ("miss32", "live65", "edit") if args.library == "shipping" else tuple(INPUTS)
    if not args.all and args.kind not in supported:
        parser.error("the shipping library exposes pairs through map_iter_next; forked single-field projections require the historical library")
    if args.products:
        available = json.loads(args.products.read_text())
    else:
        with (args.cache / "frozen.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            available = build(args, supported if args.all else (args.kind,))
    cases = {name: spec for name, spec in available.items()
             if (args.all or name.split("/")[0] == args.kind)
             and (not args.shape or name.split("/")[1] == args.shape)
             and (not args.layout or name.split("/")[2] == args.layout)}
    if not cases:
        parser.error("no original marked input matches the selection")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    frames = args.cache / "frames"
    for name, body in data("frames").items():
        put(frames, name, body)
    rng = random.Random(args.seed)
    plans, pilots = [], {}
    for name, spec in cases.items():
        one = {role: measure(spec["arms"][role], 1, frames, args.sibling) for role in ARMS}
        initial = max(1, spec["calls"] // 32)
        samples = {role: measure(spec["arms"][role], initial, frames, args.sibling) for role in ARMS}
        fastest = min(sample["elapsed_ns"] for sample in samples.values())
        calls = max(1, math.ceil(initial * args.target_ms * 1_000_000 / fastest))
        pilots[name] = {"one_call": one, "pilot": samples, "calls": calls}
        base = list(ARMS)
        rng.shuffle(base)
        for block in range(args.blocks):
            order = base[block % 4:] + base[:block % 4]
            plans.append((name, block, order[::-1] if block // 4 % 2 else order))
    rng.shuffle(plans)
    observations, ratios = [], defaultdict(lambda: defaultdict(list))
    for name, block, order in plans:
        calls = pilots[name]["calls"]
        for attempt in range(24):
            samples = {role: measure(cases[name]["arms"][role], calls, frames, args.sibling) for role in order}
            accepted = all(not sample["sibling_ticks"] for sample in samples.values())
            observations.append({"case": name, "block": block, "attempt": attempt,
                                 "order": order, "accepted": accepted, "arms": samples})
            if accepted:
                for role in ("before", "cpp", "rust"):
                    ratios[name][role].append(samples["after"]["elapsed_ns"] / samples[role]["elapsed_ns"])
                break
        else:
            raise RuntimeError(f"the sibling remained busy for {name}")
    paired = {name: {role: statistics.median(values) for role, values in controls.items()}
              for name, controls in ratios.items()}
    report = {"seed": args.seed, "library": args.library, "blocks": args.blocks, "cpu": args.cpu, "sibling": args.sibling,
              "target_ms": args.target_ms, "pilots": pilots, "groups": observations, "after_over_control": paired}
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(paired, indent=2))


if __name__ == "__main__":
    main()
