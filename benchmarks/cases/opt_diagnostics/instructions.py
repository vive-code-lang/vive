#!/usr/bin/env python3
"""Count guest instructions inside each built native export using Callgrind."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]


def guest_instructions(path):
    fields = {}
    for line in path.read_text().splitlines():
        key, sep, value = line.partition(":")
        if sep and key in ("events", "summary", "totals"):
            fields[key] = value.split()
    counts = fields.get("totals", fields.get("summary", []))
    try:
        return int(counts[fields["events"].index("Ir")])
    except (KeyError, IndexError, ValueError) as error:
        raise ValueError(f"{path} contains no Callgrind Ir total") from error


def built_case(directory, name):
    paths = [directory / "build.json"] if directory else sorted(
        (ROOT / ".research-cache/microbench").glob("*/build.json"),
        key=lambda path: path.stat().st_mtime, reverse=True)
    for path in paths:
        if path.is_file():
            build = json.loads(path.read_text())
            row = next((case for case in build["cases"] if case["name"] == name), None)
            if row:
                return row, build["products"][row["kernel"]], path
    raise SystemExit(f"Build this case first with ./benchmarks/bench check {name} --out DIR, then pass --built DIR.")


def profile(case, product, arm, calls, seed, out):
    binding = product["arms"][arm]
    report = out / f"{arm}-{calls}.callgrind"
    output = subprocess.check_output([
        "valgrind", "--quiet", "--tool=callgrind", "--collect-atstart=no",
        "--toggle-collect=" + binding["symbol"], "--callgrind-out-file=" + str(report),
        product["driver"], case["shape"], binding["library"], binding["symbol"], str(calls), str(seed),
    ], cwd=product.get("inputs"), text=True)
    _, witness = map(int, output.split())
    return guest_instructions(report), witness


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case")
    parser.add_argument("--built", type=Path, help="directory containing benchmarks/bench build.json")
    parser.add_argument("--out", type=Path, help="retain profiles and instructions.json")
    parser.add_argument("--calls", type=int, default=128)
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--cpu", type=int, help="pin Valgrind to one Linux CPU")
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
        arms, witnesses = {}, set()
        for arm in product["arms"]:
            preflight, _ = profile(case, product, arm, 0, args.seed, dest)
            batch, witness = profile(case, product, arm, args.calls, args.seed, dest)
            instructions = batch - preflight
            if instructions <= 0:
                raise RuntimeError(f"{arm}: no additional guest instructions counted inside {product['arms'][arm]['symbol']}")
            witnesses.add(witness)
            arms[arm] = {"preflight_Ir": preflight, "batch_Ir": batch, "additional_Ir": instructions,
                         "Ir_per_call": instructions / additional_calls,
                         "Ir_per_unit": instructions / (additional_calls * case["units_per_call"])}
        if len(witnesses) != 1:
            raise RuntimeError("native arms returned different batch witnesses")
        result = {"case": args.case, "build": str(build_file), "event": "Callgrind guest instructions (Ir)",
                  "symbol_scope": "export and its callees", "calls": args.calls, "seed": args.seed,
                  "additional_export_calls": additional_calls, "unit": case["unit"], "arms": arms}
        text = json.dumps(result, indent=2) + "\n"
        if args.out:
            (dest / "instructions.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
