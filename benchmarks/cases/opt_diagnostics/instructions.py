#!/usr/bin/env python3
"""Count guest instructions inside each built native export using Callgrind."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

def guest_events(path):
    fields = {}
    for line in path.read_text().splitlines():
        key, sep, value = line.partition(":")
        if sep and key in ("events", "summary", "totals"):
            fields[key] = value.split()
    counts = fields.get("totals", fields.get("summary", []))
    events = dict(zip(fields.get("events", []), map(int, counts)))
    if "Ir" not in events:
        raise ValueError(f"{path} contains no Callgrind Ir total")
    return events


def guest_instructions(path):
    return guest_events(path)["Ir"]


def built_case(directory, name):
    if directory:
        paths = [directory / "build.json"]
    else:
        repo = next((parent for parent in Path(__file__).resolve().parents if (parent / "benchmarks/bench").is_file()), None)
        if repo is None:
            raise SystemExit("Pass --built DIR when running the profiler outside a Vive checkout.")
        paths = sorted((repo / ".research-cache/microbench").glob("*/build.json"),
                       key=lambda path: path.stat().st_mtime, reverse=True)
    for path in paths:
        if path.is_file():
            build = json.loads(path.read_text())
            row = next((case for case in build["cases"] if case["name"] == name), None)
            if row:
                return row, build["products"][row["kernel"]], path
    raise SystemExit(f"Build this case first with ./benchmarks/bench check {name} --out DIR, then pass --built DIR.")


def for_target(product, output, cpu):
    """Replay the built driver's recorded compiler commands at one Valgrind-compatible ISA."""
    source = Path(product["driver"]).parent.parent
    target = output / "native"
    def translate(arg):
        arg = arg.replace(str(source) + "/", str(target) + "/")
        for option in ("-march=", "-mcpu=", "-Ctarget-cpu="):
            if arg.startswith(option):
                return option + cpu
        return arg
    logs = (source / "runtime-commands.json", Path(product["driver"]).parent / "commands.json")
    if not all(path.is_file() for path in logs):
        raise ValueError("--target-cpu requires a normal benchmarks/bench build with compiler command logs")
    commands = []
    for log in logs:
        for original in json.loads(log.read_text()):
            command = [translate(arg) for arg in original]
            if "-o" in command:
                Path(command[command.index("-o") + 1]).parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(command, check=True)
            commands.append(command)
    (output / "target-commands.json").write_text(json.dumps(commands, indent=2) + "\n")
    return {**product, "driver": translate(product["driver"]), "arms": {
        name: {**arm, "library": translate(arm["library"]), "object": translate(arm["object"])}
        for name, arm in product["arms"].items()}}


def profile(case, product, arm, calls, seed, out, options):
    binding = product["arms"][arm]
    report = out / f"{arm}-{calls}.callgrind"
    output = subprocess.check_output([
        "valgrind", "--quiet", "--tool=callgrind", *options, "--collect-atstart=no",
        "--toggle-collect=" + binding["symbol"], "--callgrind-out-file=" + str(report),
        product["driver"], case["shape"], binding["library"], binding["symbol"], str(calls), str(seed),
    ], cwd=product.get("inputs"), text=True)
    _, witness = map(int, output.split())
    return guest_events(report), witness


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case")
    parser.add_argument("--built", type=Path, help="directory containing benchmarks/bench build.json")
    parser.add_argument("--out", type=Path, help="retain profiles and instructions.json")
    parser.add_argument("--calls", type=int, default=128)
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--cpu", type=int, help="pin Valgrind to one Linux CPU")
    parser.add_argument("--target-cpu", help="rebuild the recorded native products for an explicit ISA, e.g. x86-64-v3")
    parser.add_argument("--cache", action="store_true", help="include simulated instruction and data cache events")
    parser.add_argument("--branches", action="store_true", help="include simulated conditional and indirect branch events")
    args = parser.parse_args()
    if args.calls < 1:
        parser.error("--calls must be positive")
    if not shutil.which("valgrind"):
        raise SystemExit("Install Valgrind on a supported Linux host and run this command beside the built drivers.")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    case, product, build_file = built_case(args.built, args.case)
    # The common driver first runs the same full correctness oracle in both profiles.
    # The nonzero run then executes min(calls,64) warm-up and calls measured operations.
    additional_calls = args.calls + min(args.calls, 64)
    with tempfile.TemporaryDirectory(prefix="vive-instructions-") as temp:
        dest = args.out.resolve() if args.out else Path(temp)
        dest.mkdir(parents=True, exist_ok=True)
        if args.target_cpu:
            product = for_target(product, dest, args.target_cpu)
        options = (["--cache-sim=yes"] if args.cache else []) + (["--branch-sim=yes"] if args.branches else [])
        arms, witnesses = {}, set()
        for arm in product["arms"]:
            preflight, _ = profile(case, product, arm, 0, args.seed, dest, options)
            batch, witness = profile(case, product, arm, args.calls, args.seed, dest, options)
            additional = {name: count - preflight[name] for name, count in batch.items()}
            instructions = additional["Ir"]
            if instructions <= 0:
                raise RuntimeError(f"{arm}: no additional guest instructions counted inside {product['arms'][arm]['symbol']}")
            witnesses.add(witness)
            arms[arm] = {"preflight_Ir": preflight["Ir"], "batch_Ir": batch["Ir"], "additional_Ir": instructions,
                         "Ir_per_call": instructions / additional_calls,
                         "Ir_per_unit": instructions / (additional_calls * case["units_per_call"])}
            if options:
                arms[arm]["events"] = {"preflight": preflight, "batch": batch, "additional": additional}
        if len(witnesses) != 1:
            raise RuntimeError("native arms returned different batch witnesses")
        result = {"case": args.case, "build": str(build_file), "event": "Callgrind guest instructions (Ir)",
                  "symbol_scope": "export and its callees", "calls": args.calls, "seed": args.seed,
                  "additional_export_calls": additional_calls, "unit": case["unit"],
                  "target_cpu": args.target_cpu or "as built", "simulator_options": options, "arms": arms}
        text = json.dumps(result, indent=2) + "\n"
        if args.out:
            (dest / "instructions.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
