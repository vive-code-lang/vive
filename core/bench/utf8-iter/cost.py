"""Count complete UTF-8 iterator requests and the character or byte loop they call."""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import cache
from itertools import product
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "bench/owned-vector"))
from scoped_ir import read

ROLES = ("vive", "rust", "icu")
SHAPES = ("ascii", "mixed")
DIRECTIONS = ("forward", "reverse", "alternate")
ITERATORS = ("char_indices", "chars", "bytes")
FLAGS = ["-O3", "-march=x86-64-v3"]


def run(command, *, cwd=None):
    proc = subprocess.run(command, cwd=cwd, text=True, capture_output=True,
                          env=os.environ | {"LD_BIND_NOW": "1"})
    if proc.returncode:
        raise RuntimeError((list(map(str, command)), proc.returncode, proc.stdout[-300:], proc.stderr[-1200:]))
    return proc.stdout


def input_bytes(n, shape):
    unit = "A¢B🙂星éCDE".encode()
    return unit * (n // len(unit)) + b"A" * (n % len(unit)) if shape else b"A" * n


@cache
def expected_frame(n, shape, style, family):
    raw = input_bytes(n, shape)
    if family == 2:
        items = deque((2**64 - 1, byte) for byte in raw)
    else:
        items = deque()
        offset = 0
        for char in raw.decode():
            items.append((offset if family == 0 else 2**64 - 1, ord(char)))
            offset += len(char.encode())
    frame = bytearray()
    for ordinal in range(len(items)):
        back = style == 1 if style < 2 else (ordinal + style) & 1
        frame.extend(struct.pack("<QQ", *(items.pop() if back else items.popleft())))
    return bytes(frame)


@cache
def expected(n, shape, style, family):
    frame = expected_frame(n, shape, style, family)
    value = 17 + len(frame) // 16
    for octet in frame:
        value = (33 * value + octet) & (2**64 - 1)
    return value


def build(issuer, out, *, fixture=HERE):
    """Export the original checked body and preserve the two measured loop boundaries."""
    out.mkdir()
    cc = os.environ.get("CC", "clang-18")
    cxx = os.environ.get("CXX", "clang++-18")
    rust = os.environ.get("RUSTC", "rustc")
    version = run([rust, "--version"]).strip()
    if not version.startswith("rustc 1.88.0 "):
        raise ValueError(f"the original iterator control uses Rust 1.88.0, found {version}")
    source = fixture / "client.vive"
    unit = run([issuer / ".lake/build/bin/nativeC", "export", source, "iterate", "vive_iterate"])
    worker = fixture.parents[1] / "bench/slice-match/query-only/Worker.lean"
    bindings = {}
    for name in ("char_stream", "byte_stream"):
        symbol = run([os.environ.get("LAKE", "lake"), "env", "lean", "--run", worker,
                      source, "iterate", name], cwd=issuer).strip()
        declaration = "static inline bool " + symbol + "("
        if unit.count(declaration) != 2:
            raise ValueError(f"cannot bind checked {name} worker {symbol}")
        unit = unit.replace(declaration, "__attribute__((noinline)) bool " + name + "(")
        unit = unit.replace(symbol + "(", name + "(")
        bindings[name] = symbol
    (out / "unit.c").write_text(unit)
    main = out / "main.o"
    run([cc, *FLAGS, "-std=c11", "-c", fixture / "cost.c", "-o", main])
    run([cc, *FLAGS, "-std=c11", "-I", issuer / "runtime", "-c", out / "unit.c", "-o", out / "vive.o"])
    run([cc, *FLAGS, out / "vive.o", main, "-o", out / "vive"])
    run([cxx, *FLAGS, "-std=c++20", "-stdlib=libstdc++", "-c", fixture / "cost.cpp", "-o", out / "icu.o"])
    run([cxx, *FLAGS, "-stdlib=libstdc++", out / "icu.o", main, "-o", out / "icu"])
    run([rust, "--edition=2021", "--crate-type=staticlib", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
         "-C", "panic=abort", fixture / "cost.rs", "-o", out / "stock.a"])
    run([cc, main, out / "stock.a", "-ldl", "-lm", "-lpthread", "-o", out / "rust"])
    return {"rust": version, "clang": run([cc, "--version"]).splitlines()[0],
            "icu": run(["pkg-config", "--modversion", "icu-uc"]).strip(), "workers": bindings}


def measure(programs, out, inputs, *, jobs=1, counters=True):
    """Compare each whole-export edge with a separately marked loop and independent output."""
    out.mkdir(parents=True, exist_ok=True)

    def observe(key):
        n, shape, style, family = key
        args = list(map(str, key))
        gold = expected(*key)
        row = dict(n=n, input=SHAPES[shape], direction=DIRECTIONS[style], iterator=ITERATORS[family])
        region = "byte_stream" if family == 2 else "char_stream"
        controls, profiles = [], []
        for role in ROLES:
            exe = programs / role
            if int(run([exe, *args])) != gold:
                raise ValueError(f"{role} changed the iterator result for {key}")
            controls.append([role, *key, gold])
            if not counters or n < 4096:
                continue
            for scope, symbol in (("whole", "vive_iterate"), ("iteration", region)):
                trace = out / f"{role}-{n}-{shape}-{style}-{family}-{scope}.callgrind"
                value = run(["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                             "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(trace), exe, *args])
                if int(value) != gold:
                    raise ValueError(f"{role}/{scope} changed the iterator result for {key}")
                pid, total, edges = read(trace, [region] if scope == "whole" else [])
                if not 0 < total < 1 << 63:
                    raise ValueError(f"invalid guest instruction count in {trace}")
                if scope == "whole":
                    edge = edges[region]
                elif total != edge:
                    raise ValueError(f"{role} whole-call edge differs from its measured {region} for {key}")
                row[role + "_" + scope] = total
                profiles.append([pid, role, *key, scope, total, gold])
        return row, controls, profiles

    rows, controls, profiles = [], [], []
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        for row, checks, marks in workers.map(observe, inputs):
            if marks:
                rows.append(row)
            controls.extend(checks)
            profiles.extend(marks)
    if rows:
        with (out / "paired.tsv").open("w") as stream:
            writer = csv.DictWriter(stream, rows[0], delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    for name, data in (("controls", controls), ("profiles", profiles)):
        (out / (name + ".json")).write_text(json.dumps(data) + "\n")
    return rows, controls, profiles


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("issuer", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    issuer, out = args.issuer.resolve(), args.out.resolve()
    info = build(issuer, out)
    rows, controls, profiles = measure(out, out, product((0, 16, 4096, 65536), range(2), range(3), range(3)))
    result = info | {"source": run(["git", "-C", HERE, "rev-parse", "HEAD"]).strip(),
                     "issuer": run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(),
                     "cells": len(rows), "profiles": len(profiles), "controls": len(controls)}
    (out / "qualification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)
