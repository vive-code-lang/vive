"""Count checked UTF-8 range queries separately from validating and owning the input."""
import argparse
import csv
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "bench/owned-vector"))
from scoped_ir import read

FLAGS = ["-O3", "-march=x86-64-v3"]
ROLES = ("rust", "vive", "icu")
SCOPES = (("whole", "vive_ranges"), ("views", "range_loop"))


def run(command, *, cwd=None):
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True,
                            env=os.environ | {"LD_BIND_NOW": "1"})
    if result.returncode:
        raise RuntimeError((list(map(str, command)), result.returncode, result.stdout[-450:], result.stderr[-1300:]))
    return result.stdout


def build(issuer, out, *, fixture=HERE, borrowed=None):
    """Build the original three exported bodies and their untimed result driver."""
    out.mkdir()
    cc, cxx = os.environ.get("CC", "/usr/bin/clang-18"), os.environ.get("CXX", "/usr/bin/clang++-18")
    rust = os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    if not version.startswith("rustc 1.88.0 "):
        raise ValueError(f"the original UTF-8 controls use Rust 1.88.0, found {version}")
    source = borrowed or fixture / "ranges.vive"
    bins = issuer / ".lake/build/bin"
    checked = run([bins / "vive", "check", source]).strip()
    unit = run([bins / "nativeC", "export", source, "ranges", "vive_ranges"])
    worker = fixture.parents[1] / "bench/slice-match/query-only/Worker.lean"
    symbol = run([os.environ.get("LAKE", "lake"), "env", "lean", "--run", worker, source,
                  "ranges", "range_loop"], cwd=issuer).strip()
    declaration = "static inline bool " + symbol + "("
    if unit.count(declaration) != 2:
        raise ValueError(f"cannot bind the checked range loop {symbol}")
    unit = unit.replace(declaration, "__attribute__((noinline)) bool range_loop(").replace(symbol + "(", "range_loop(")
    (out / "unit.c").write_text(unit)
    main = out / "main.o"
    run([cc, *FLAGS, "-std=c11", "-c", fixture / "ranges.c", "-o", main])
    run([cc, *FLAGS, "-std=c11", "-I", issuer / "runtime", "-c", out / "unit.c", "-o", out / "vive.o"])
    run([cc, *FLAGS, out / "vive.o", main, "-o", out / "vive"])
    mode = ["-DBORROWED_INPUT"] if borrowed else []
    run([cxx, *FLAGS, *mode, "-std=c++20", "-stdlib=libstdc++", "-c", fixture / "ranges.cpp", "-o", out / "icu.o"])
    run([cxx, *FLAGS, "-stdlib=libstdc++", out / "icu.o", main, "-o", out / "icu"])
    mode = ["--cfg", "borrowed_input"] if borrowed else []
    run([rust, *mode, "--edition=2021", "--crate-type=staticlib", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
         "-C", "panic=abort", fixture / "ranges.rs", "-o", out / "stock.a"])
    run([cc, main, out / "stock.a", "-ldl", "-lm", "-lpthread", "-o", out / "rust"])
    return {"rust": version, "clang": run([cc, "--version"]).splitlines()[0],
            "icu": run(["pkg-config", "--modversion", "icu-uc"]).strip(), "checked": checked,
            "input_mode": "borrowed" if borrowed else "owned", "range_loop": symbol}


def measure(programs, out, inputs, *, expected=None):
    """Observe complete results and confirm each isolated loop equals its whole-call edge."""
    out.mkdir(parents=True, exist_ok=True)
    rows, profiles, controls = [], [], []
    for n, shape, rounds in inputs:
        args = list(map(str, (n, shape, rounds)))
        gold = expected[n, shape, rounds] if expected is not None else int(run([programs / "rust", *args]))
        row = {"n": n, "shape": "mixed" if shape else "ascii", "rounds": rounds}
        for role in ROLES:
            exe = programs / role
            if int(run([exe, *args])) != gold:
                raise ValueError(f"{role} changed the complete UTF-8 range result for {args}")
            controls.append([role, n, shape, rounds, gold])
            if n < 64 or rounds == 0:
                continue
            for scope, symbol in SCOPES:
                path = out / f"{role}-{n}-{shape}-{rounds}-{scope}.callgrind"
                result = run(["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                              "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(path), exe, *args])
                if int(result) != gold:
                    raise ValueError(f"{role}/{scope} changed the complete range result for {args}")
                pid, total, edges = read(path, ["range_loop"] if scope == "whole" else [])
                if not 0 < total < 1 << 63:
                    raise ValueError(f"invalid guest instruction count in {path}")
                if scope == "whole":
                    edge = edges["range_loop"]
                elif total != edge:
                    raise ValueError(f"the isolated loop disagrees with the whole-call edge for {role}/{args}")
                row[role + "_" + scope] = total
                profiles.append([pid, role, n, shape, rounds, scope, total, gold])
        if n >= 64 and rounds:
            rows.append(row)
    with (out / "paired.tsv").open("w") as stream:
        writer = csv.DictWriter(stream, rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    for name, data in (("controls", controls), ("profiles", profiles)):
        (out / (name + ".json")).write_text(json.dumps(data) + "\n")
    return rows, profiles, controls


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("issuer", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--borrowed", type=Path, metavar="VIVE", help="run the raw-input client in all three languages")
    args = parser.parse_args()
    issuer, out = args.issuer.resolve(), args.out.resolve()
    info = build(issuer, out, borrowed=args.borrowed.resolve() if args.borrowed else None)
    rows, profiles, controls = measure(out, out, product((0, 7, 64, 65536), (0, 1), (0, 64, 4096)))
    result = info | {"source": run(["git", "-C", HERE, "rev-parse", "HEAD"]).strip(),
                     "issuer": run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(),
                     "cells": len(rows), "profiles": len(profiles), "controls": len(controls)}
    (out / "qualification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)
