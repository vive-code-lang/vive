"""Prepare, validate, observe seeks, plan, and measure five public query arms.

Usage: public_link.py MODE WORK --manifest MANIFEST [options]

The JSON manifest supplies an absolute fixture_creator executable, binaries for
scalar, ordinary, plugin-scalar, plugin-native, and plugin-bitcode, and an
absolute build_provenance JSON path. No compiler is invoked.

Prepare creates the usual stored fixture; validate uses untimed copies. Plan
writes planned.json from validated cases. Measure consumes that stored plan,
requires --server-cpus, --client-cpu and --seek-proof, and preserves one first
request, three untimed warmups, and 64 repeated requests per fresh server. The
fixture is copied for each server; the OS cache is not flushed.

Seek consumes separate diagnostic builds from --diagnostics, checks all thirty
arm/cursor-case observations, and writes diagnostics/seek-proof.json.
"""

import argparse
import os
from pathlib import Path
import random
import sys

import public
import seek


ARMS = ("scalar", "ordinary", "plugin-scalar", "plugin-native", "plugin-bitcode")
BLOCKS = 30


def make_plan(cases, seed):
    """Three ten-order Williams cycles, with cases shuffled within each block."""
    rng = random.Random(seed)
    names = [case["name"] for case in cases]
    plan = []
    for cycle in range(3):
        labels = list(ARMS)
        rng.shuffle(labels)
        orders = [tuple(labels[(index + shift) % 5] for index in (0, 1, 4, 2, 3))
                  for shift in range(5)]
        orders += [tuple(reversed(order)) for order in orders]
        rng.shuffle(orders)
        for offset, order in enumerate(orders):
            shuffled_cases = names.copy()
            rng.shuffle(shuffled_cases)
            plan.extend({"case": name, "block": cycle * 10 + offset, "order": list(order)}
                        for name in shuffled_cases)
    return plan


def manifest_paths(path):
    manifest = public.load(path)
    if set(manifest["binaries"]) != set(ARMS):
        raise ValueError(f"Manifest binaries must contain exactly {ARMS}")
    binaries = {arm: Path(manifest["binaries"][arm]) for arm in ARMS}
    creator = Path(manifest["fixture_creator"])
    provenance = Path(manifest["build_provenance"])
    for executable in (creator, *binaries.values()):
        if not executable.is_absolute() or not executable.is_file() or not os.access(executable, os.X_OK):
            raise ValueError(f"Expected an absolute executable path: {executable}")
    if not provenance.is_absolute() or not provenance.is_file():
        raise ValueError(f"Expected an absolute build-provenance JSON path: {provenance}")
    public.load(provenance)
    return creator, binaries, provenance


def validated_cases(work, binaries):
    validated = public.load(work / "validated.json")
    if validated["binaries"] != {arm: str(path) for arm, path in binaries.items()}:
        raise ValueError("Validate these exact supplied binary paths before planning")
    cases = public.load(work / "cases.json")
    if len(cases) != 12 or validated["cases"] != len(cases):
        raise ValueError("Expected the twelve validated public query cases")
    return cases


def stored_plan(work, binaries, cases):
    planned = public.load(work / "planned.json")
    if (planned["arms"] != list(ARMS)
            or planned["binaries"] != {arm: str(path) for arm, path in binaries.items()}
            or planned["cases"] != [case["name"] for case in cases]
            or planned["blocks_per_case"] != BLOCKS):
        raise ValueError("Stored plan does not match these validated arms and cases")
    groups = planned["groups"]
    expected = {(case["name"], block) for case in cases for block in range(BLOCKS)}
    if (len(groups) != len(expected)
            or {(group["case"], group["block"]) for group in groups} != expected
            or any(sorted(group["order"]) != sorted(ARMS) for group in groups)):
        raise ValueError("Stored plan must contain every case/block and all five arms once")
    return planned


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "validate", "seek", "plan", "measure"))
    parser.add_argument("work", type=Path)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--seek-proof", type=Path)
    parser.add_argument("--diagnostics", type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--seed", type=int, default=20261026)
    parser.add_argument("--server-cpus", type=public.cpu_list)
    parser.add_argument("--client-cpu", type=int)
    args = parser.parse_args()
    args.work = args.work.resolve()
    args.manifest = args.manifest.resolve()
    args.invocation = [sys.executable, *sys.argv]
    args.original, binaries, args.build_provenance = manifest_paths(args.manifest)
    if args.mode == "measure" and (args.server_cpus is None or args.client_cpu is None
                                   or args.seek_proof is None):
        parser.error("measure requires --server-cpus, --client-cpu, and --seek-proof")
    if args.mode == "seek" and args.diagnostics is None:
        parser.error("seek requires --diagnostics")
    if args.client_cpu is not None:
        os.sched_setaffinity(0, {args.client_cpu})

    if args.mode == "plan":
        cases = validated_cases(args.work, binaries)
        public.save(args.work / "planned.json", {
            "seed": args.seed, "arms": list(ARMS), "blocks_per_case": BLOCKS,
            "cases": [case["name"] for case in cases],
            "binaries": {arm: str(path) for arm, path in binaries.items()},
            "manifest": str(args.manifest), "build_provenance": str(args.build_provenance),
            "groups": make_plan(cases, args.seed),
        })
        return

    try:
        if args.mode == "prepare":
            public.prepare(args)
        elif args.mode == "validate":
            public.validate(args, binaries)
        elif args.mode == "seek":
            validated_cases(args.work, binaries)
            args.public_work = args.work
            args.output = args.diagnostics.resolve()
            seek.collect(args, ARMS)
        else:
            cases = validated_cases(args.work, binaries)
            planned = stored_plan(args.work, binaries, cases)
            args.seed = planned["seed"]
            public.measure(args, binaries, planned["groups"])
            public.save(args.work / "complete.json", {
                "status": "complete", "cases": len(cases), "blocks_per_case": BLOCKS,
                "groups": len(planned["groups"]),
                "servers": sum(len(group["order"]) for group in planned["groups"]),
                "plan": str(args.work / "measured/plan.json"),
                "protocol": str(args.work / "measured/protocol.json"),
                "manifest": str(args.manifest),
                "build_provenance": str(args.build_provenance),
            })
    except Exception as error:
        public.save(args.work / f"{args.mode}-failure.json", {
            "invocation": args.invocation, "cwd": str(Path.cwd()), "error": repr(error),
        })
        raise


if __name__ == "__main__":
    main()
