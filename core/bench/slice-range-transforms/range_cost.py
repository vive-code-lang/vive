"""Measure the exact checked range operation separately from allocation and destruction."""
from functools import cache
from pathlib import Path
import csv
import json
import os
import re
import subprocess as sp
import sys

core, issuer, out = map(Path, sys.argv[1:])
out.mkdir()
here = core / "bench/slice-range-transforms"
sys.path.insert(0, str(here))
from client import make
from model import model
sys.path.insert(0, str(core/"bench/owned-vector"))
from scoped_ir import read

bins = issuer / ".lake/build/bin"
worker = core / "bench/slice-match/query-only/Worker.lean"
cc, cxx = "/usr/bin/clang-18", "/usr/bin/clang++-18"
flags = ["-O3", "-march=x86-64-v3"]
symbols = [
    ("vector_swap_with_slice", "xatu_separate"),
    ("vector_swap_disjoint_slices", "xatu_disjoint"),
    ("vector_copy_within_words", "xatu_copy"),
]

def run(argv):
    proc = sp.run(argv, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError((list(map(str, argv)), proc.returncode, proc.stdout[-1700:], proc.stderr[-2200:]))
    return proc.stdout

def cases(n, kind):
    q = n // 4
    operations = [
        ("entire",           (0, n, 0, n, 0)),
        ("different-offset", (0, q, n-q, n, 0)),
        ("unequal-refusal",  (0, q, 0, q+1, 0)),
        ("siblings-forward", (0, q, n-q, n, 1)),
        ("siblings-reverse", (n-q, n, 0, q, 1)),
        ("overlap-refusal",  (0, 2*q, q, 3*q, 1)),
        ("empty",            (q, q, q, q, 1)),
    ]
    if kind == "word":
        operations += [
            ("copy-right-overlap", (0, 2*q, q, 0, 2)),
            ("copy-left-overlap",  (q, 3*q, 0, 0, 2)),
            ("copy-disjoint",      (0, q, n-q, 0, 2)),
            ("copy-self",          (q, 3*q, q, 0, 2)),
        ]
    return [(label, (n, n, *args, 0)) for label, args in operations]

@cache
def digest(case, kind):
    return model(case, kind, -1)[0][1]

driver = out / "driver.c"
driver.write_text("""#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_ranges(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t*);
int main(int argc, char** argv) {
    if (argc != 9) return 2;
    uint64_t a[8], h = 0;
    for (int i = 0; i < 8; ++i) a[i] = strtoull(argv[i+1], NULL, 10);
    if (!vive_ranges(a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7],&h)) return 1;
    printf("%" PRIu64 "\\n", h);
    return 0;
}
""")
run([cc, *flags, "-std=c11", "-c", driver, "-o", out/"driver.o"])
checks, reference, profiles, rows = [], [], [], []
for kind in ("word", "owner"):
    d = out/kind
    d.mkdir()
    src = make(d, kind)
    (d/"checked.stdout").write_text(run([bins/"vive", "check", src]))
    unit = run([bins/"nativeC", "export", src, "ranges", "vive_ranges"])
    (d/"pristine.c").write_text(unit)
    outlined = unit
    for op, exported in symbols[:3 if kind == "word" else 2]:
        original = run(["lean", "--run", worker, src, "ranges", op]).strip()
        outlined, uses = re.subn(r"\b"+original+r"\(", exported+"(", outlined)
        assert uses >= 3
        outlined, forms = re.subn(r"static inline (bool|int) "+exported+r"\(", r"__attribute__((noinline)) \1 "+exported+"(", outlined)
        assert forms == 2
    (d/"outlined.c").write_text(outlined)
    for role, source in [("pristine", d/"pristine.c"), ("vive", d/"outlined.c"), ("clang", here/"cost.cpp")]:
        link = cxx if role == "clang" else cc
        opts = ["-std=c++20", "-stdlib=libstdc++"] if role == "clang" else ["-std=c11", "-I", issuer/"runtime"]
        if role == "clang" and kind == "owner":
            opts.append("-DOWNED")
        run([link, *flags, *opts, "-c", source, "-o", d/(role+".o")])
        run([link, d/(role+".o"), out/"driver.o", "-pthread", "-ldl", "-lm", "-o", d/role])
        for n in (0, 1, 7, 32, 4096, 65536):
            for label, case in cases(n, kind):
                answer = int(run([d/role, *map(str, case)]))
                assert answer == digest(case, kind), (kind, role, case, answer)
                checks.append((kind, role, label, case, answer))
    for n in (0, 7):
        for label, case in cases(n, kind):
            observed = json.loads(run([bins/"nativeC", "reference", src, "ranges", *map(str, case), "--fuel", "3500000"]))
            assert observed == dict(status="ok", result=digest(case, kind))
            reference.append((kind, label, case, observed))
    for n in (4096, 65536):
        for label, case in cases(n, kind):
            op = symbols[case[6]][1]
            row = dict(kind=kind, n=n, operation=label)
            for role in ("vive", "clang"):
                for scope, root in [("whole", "vive_ranges"), ("region", op)]:
                    profile = d/f"{role}-{n}-{label}-{scope}.callgrind"
                    argv = ["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                            "--toggle-collect="+root, "--callgrind-out-file="+str(profile), d/role, *map(str, case)]
                    child = sp.run(argv, capture_output=True, text=True, env=os.environ|{"LD_BIND_NOW":"1"})
                    assert child.returncode == 0 and int(child.stdout) == digest(case, kind), (case, child.stderr)
                    pid, total, edges = read(profile, (op,) if scope == "whole" else ())
                    row[role+"_"+scope] = total
                    if scope == "whole":
                        edge = edges[op]
                    else:
                        assert edge == total, (kind, label, role, edge, total)
                    profiles.append(dict(kind=kind, role=role, operation=label, case=case, scope=scope,
                                         pid=pid, Ir=total, edges=edges, digest=int(child.stdout)))
            rows.append(row)
    print(kind, len(rows), "cells", flush=True)
with (out/"paired.tsv").open("w") as f:
    w = csv.DictWriter(f, list(rows[0]), delimiter="\t", lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
for name, records in [("profiles",profiles), ("controls",checks), ("reference",reference)]:
    (out/(name+".json")).write_text(json.dumps(records)+"\n")
q = dict(source=run(["git", "-C", core, "rev-parse", "HEAD"]).strip(),
         issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(), cells=len(rows),
         profiles=len(profiles), matched_edges=len(profiles)//2, controls=len(checks), reference=len(reference))
(out/"qualification.json").write_text(json.dumps(q, indent=2)+"\n")
print(q)
