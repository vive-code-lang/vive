#!/usr/bin/env python3
"""Replay the scalar UTF-8 scan and owned-copy Callgrind table."""
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from prepare import BENCH, HERE, REPO, ROLES, directory, program_source

SHAPES = ("ascii", "two-byte", "mixed", "invalid-last", "truncated", "invalid-first")
QUICK = {(4096, "mixed", 0, "scan"), (65536, "truncated", 1, "copy")}


def expected(n, name, operation):
    pattern = {"two-byte": "ñ", "mixed": "A¢B🙂星éCDE"}.get(name, "A").encode()
    data = bytearray((pattern * (n // len(pattern) + 1))[:n])
    if n and name == "invalid-last":
        data[-1] = 255
    if n >= 2 and name == "truncated":
        data[-2:] = b"\xf0\x90"
    if n and name == "invalid-first":
        data[0] = 255
    try:
        data.decode()
        scan = n << 3
        boundary = n == 0 or data[n // 2] & 192 != 128
        value = 33 + 4 * n + 2 * (n == 0) + boundary
        destination = b"\xa5" + data
    except UnicodeDecodeError as error:
        width = 0 if error.reason == "unexpected end of data" else error.end - error.start
        scan = (error.start << 3) + 1 + width
        value = 2**64 - 1
        destination = b"\xa5" * (n + 1)
    if operation == "scan":
        accepted, result = True, scan
        destination = b"\xa5" * (n + 1)
        digest = 33 + result
    else:
        accepted = (scan & 7) == 0
        result = value - 33 if accepted else value
        digest = value
        for byte in destination:
            digest = (33 * digest + byte) & (2**64 - 1)
    return bytes(data), struct.pack("<BQ", accepted, result) + data + destination, digest


def key(row):
    return int(row["n"]), row["input"], int(row["offset"]), row["operation"]


def invocation(programs, cell, role):
    n, name, offset, operation = cell
    return [programs / role, str(n), str(SHAPES.index(name)), str(offset), str(int(operation == "copy"))]


def run_checked(argv, digest):
    output = subprocess.check_output(argv, text=True, env=os.environ | {"LD_BIND_NOW": "1"})
    actual = int(output)
    if actual != digest:
        raise ValueError(f"{argv} returned {actual}, expected {digest}")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-utf8-scalar")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--recorded", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--valgrind", default="valgrind")
    args = parser.parse_args()
    base = directory(args.cache)
    source = program_source(args.repo.resolve(), base)
    sys.path.insert(0, str(source / "core/bench/owned-vector"))
    from scoped_ir import read

    original = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
    table_file = source / BENCH / "results/instructions.tsv"
    with table_file.open() as f:
        table = {key(row): {role: int(row[role]) for role in ROLES}
                 for row in csv.DictReader(f, delimiter="\t")}
    complete = args.recorded or args.full
    cells = list(table) if complete else [cell for cell in table if cell in QUICK]
    selected = set(cells)
    mode = "recorded" if args.recorded else "full" if args.full else "quick"
    folder = (args.artifacts or base / ("observations-" + mode)).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    programs = base / "programs"
    checkers = base / "frame-checkers"
    if not args.recorded and not checkers.is_dir():
        subprocess.run([sys.executable, HERE / "prepare.py", "--cache", args.cache, "--repo", args.repo], check=True)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})

    witnesses = {}
    checked = 0
    for role, n, name, offset, owned, archived in original["controls"]:
        operation = "copy" if owned else "scan"
        cell = n, name, offset, operation
        if not complete and cell not in selected:
            continue
        shape = n, name, operation
        if shape not in witnesses:
            witnesses[shape] = expected(*shape)
        data, frame, digest = witnesses[shape]
        if archived != digest:
            raise ValueError(f"Independent Unicode oracle differs for {cell} and {role}")
        if not args.recorded:
            run_checked(invocation(programs, cell, role), archived)
            cmd = [checkers / role, str(n), str(offset), str(owned)]
            if subprocess.check_output(cmd, input=data) != frame:
                raise ValueError(f"Result, source or destination bytes changed for {cell} and {role}")
        checked += 1

    archived_rows = {(key(p), p["role"]): p for p in original["profiles"]}
    rows = []
    if not args.check_only:
        for cell in cells:
            n, name, offset, operation = cell
            for role in ROLES:
                argv = invocation(programs, cell, role)
                basename = "-".join([role, *argv[1:]]) + ".callgrind"
                path = folder / basename
                saved = archived_rows[cell, role]
                if args.recorded:
                    path.write_text(original["traces"][basename])
                else:
                    symbol = "vive_owned" if operation == "copy" else "vive_scan"
                    cmd = [args.valgrind, "--tool=callgrind", "--quiet", "--collect-atstart=no",
                           "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(path), *argv]
                    run_checked(cmd, witnesses[n, name, operation][2])
                pid, ir, _ = read(path)
                if saved["Ir"] != table[cell][role] or saved["digest"] != witnesses[n, name, operation][2]:
                    raise ValueError(f"Original profile and published row disagree for {cell} and {role}")
                if args.recorded and (pid != saved["pid"] or ir != saved["Ir"]):
                    raise ValueError(f"Recovered Callgrind totals disagree with the original for {cell} and {role}")
                rows.append(dict(n=n, input=name, offset=offset, operation=operation, role=role,
                                 pid=pid, Ir=ir, recorded_Ir=saved["Ir"], digest=saved["digest"]))
    report = dict(scope=mode, cpu=args.cpu, controls=checked, complete_output_checks=0 if args.recorded else checked, profiles=rows,
                  identical_instruction_counts=sum(row["Ir"] == row["recorded_Ir"] for row in rows),
                  original=original["qualification"])
    if not args.recorded:
        report["products"] = json.loads((programs / "products.json").read_text())
    (folder / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{mode}: {checked} Unicode checks, {len(rows)} marked profiles, "
          f"{report['identical_instruction_counts']} identical instruction counts")


if __name__ == "__main__":
    main()
