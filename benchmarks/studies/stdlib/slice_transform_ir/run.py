"""Repeat original whole-call and operation-only slice instruction profiles."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import PROFILES, options, prepare


def observe(source, products, rows, output):
    spec = importlib.util.spec_from_file_location("original_scoped_ir", source / "bench/owned-vector/scoped_ir.py")
    counter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(counter)
    observations = []
    previous_edge = None
    for i, cell in enumerate(rows):
        profile = output / f"{i:03d}-{cell['kind']}-{cell['operation']}-{cell['role']}-{cell['scope']}.callgrind"
        argv = ["valgrind", *cell["flags"], "--callgrind-out-file=" + str(profile),
                str(products / cell["program"]), *cell["args"]]
        digest = int(subprocess.check_output(argv, env=os.environ | {"LD_BIND_NOW": "1"}, text=True))
        pid, ir, edges = counter.read(profile, cell["edges"].keys())
        if digest != cell["digest"]:
            raise ValueError(f"{cell['program']} returned {digest}, expected {cell['digest']}")
        if cell["scope"] == "whole":
            previous_edge, = edges.values()
        elif ir != previous_edge:
            raise ValueError(f"region {ir} differs from its whole-call edge {previous_edge}")
        observations.append({**cell, "prepared_Ir": cell["Ir"], "Ir": ir, "edges": edges,
                             "pid": pid, "digest": digest, "argv": argv})
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--full", action="store_true", help="repeat both sizes and every original operation")
    parser.add_argument("--profiles-out", type=Path, help="retain the raw Callgrind outputs in this directory")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    source, products = prepare(args.profile, args.cache.resolve(), args.repo.resolve(),
                               args.lake, args.issuer_core, args.rustc)
    all_rows = json.loads((products / "actors.json").read_text())
    operations = PROFILES[args.profile][-1]
    rows = all_rows if args.full else [r for r in all_rows if r["n"] == 4096 and (r["kind"], r["operation"]) in operations]
    if args.profiles_out:
        output = args.profiles_out.resolve()
        output.mkdir(parents=True, exist_ok=True)
        observed = observe(source, products, rows, output)
    else:
        with tempfile.TemporaryDirectory(prefix="vive-slice-ir-") as temporary:
            observed = observe(source, products, rows, Path(temporary))
    matches = sum(r["Ir"] == r["original_Ir"] for r in observed)
    result = dict(profile=args.profile, full=args.full, observations=len(observed),
                  exact_original_Ir=matches, rows=observed)
    if args.json_out:
        args.json_out.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{args.profile}: {len(observed)} whole/region instruction observations, "
          f"{matches} equal the original counts; all digests and named callee edges matched")


if __name__ == "__main__":
    main()
