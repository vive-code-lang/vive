"""Measure the named original mutable chunk and disjoint endpoint regions."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import build, options, original


def arguments(role, row):
    if role == "endpoint":
        return [row["n"], *row["ranges"], row["nested"]]
    return [row[k] for k in ("n", "width", "kind", "alternate")]


def bounded(role, row):
    if role == "endpoint":
        return (row["n"] == 17 and row["case"] in ("first", "last") or
                row["n"] == 4096 and row["case"] == "gapped-eight" and row["nested"] == 1)
    return row["n"] == 4096 and row["kind"] == 0 and ((row["width"], row["alternate"]) in ((1, 0), (8, 1)))


def observe(role, client, rows, directory):
    results = []
    for i, row in enumerate(rows):
        for arm in ("vive", "rust"):
            raw = directory / f"{i:02d}-{arm}.callgrind"
            argv = ["valgrind", "--tool=callgrind", "--instr-atstart=no", "--callgrind-out-file=" + str(raw),
                    str(client), arm, *map(str, arguments(role, row))]
            run = subprocess.run(argv, check=True, capture_output=True)
            raw.with_suffix(".stdout").write_bytes(run.stdout)
            raw.with_suffix(".stderr").write_bytes(run.stderr)
            ir = int(re.search(r"^totals:\s+(\d+)", raw.read_text(), re.MULTILINE)[1])
            digest = int(run.stdout)
            if (ir, digest) != (row[arm], row["digest"]):
                raise ValueError(f"{arm} {argv[-len(arguments(role, row)):]} returned {(ir, digest)}")
            results.append(dict(input=arguments(role, row), case=row.get("case"), arm=arm,
                                Ir=ir, original_Ir=row[arm], digest=digest, argv=argv))
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    options(p)
    p.add_argument("--full", action="store_true")
    p.add_argument("--raw", type=Path)
    p.add_argument("--json-out", type=Path)
    args = p.parse_args()
    client = build(args.role, args.cache.resolve(), args.repo.resolve(), args.lake, args.cc, args.rustc, args.issuer_core)
    all_rows = original(args.role)["rows"]
    rows = all_rows if args.full else [r for r in all_rows if bounded(args.role, r)]
    if args.raw:
        args.raw.mkdir(parents=True, exist_ok=True)
        results = observe(args.role, client, rows, args.raw.resolve())
    else:
        with tempfile.TemporaryDirectory() as folder:
            results = observe(args.role, client, rows, Path(folder))
    if args.json_out:
        args.json_out.write_text(json.dumps(dict(role=args.role, rows=results), indent=2) + "\n")
    print(f"{len(results)} original {args.role} instructions and complete parent digests matched")


if __name__ == "__main__":
    main()
