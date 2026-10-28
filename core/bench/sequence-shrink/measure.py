"""Measure shrinking vector, heap and wrapped deque storage against Rust 1.88."""
import argparse
import csv
from functools import cache
from itertools import product
import json
from pathlib import Path
import shutil
import sys

from check import CORE, FAMILIES, HERE, fixture
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import ARMS, LAYOUTS, SIZES, build, measure, run, write_ratios

KINDS = {f"seq_{family}_{payload}": (family, payload)
         for family, payload in product(FAMILIES, ("word", "owner"))}
MODES = range(5)


@cache
def expected(kind, n, mode):
    family, _payload = KINDS[kind]
    length = n // 16 if mode == 2 else 0 if mode == 4 else n // 2
    front = length // 2
    order = (list(reversed(range(front))) + list(range(front, length))
             if family == "deque" else reversed(range(length)))
    h = (7 * 33 + 1) * 33 + 1
    for tag in order:
        h = (h * 33 + tag) % (1 << 64)
    return h, length


def prepare(directory, kind):
    family, payload = KINDS[kind]
    directory.mkdir()
    fixture(directory, family, payload)
    source = (HERE / "lifecycle.vive.in").read_text().replace("@FAMILY@", family).replace("@KIND@", kind)
    (directory / "workload.vive").write_text(source)
    shutil.copyfile(HERE / "clock.rs", directory / "clock.rs")


def controls(directory):
    directory.mkdir(parents=True)
    env = {}
    native = refs = allocations = 0
    with (directory / "allocations.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "arm", "malloc", "calloc", "initial_realloc",
                        "frees", "resizes", "sixteen_byte", "original_payloads", "digest"))
        for kind, (_family, payload) in KINDS.items():
            src = directory / (kind + "-source")
            prepare(src, kind)
            files = directory / kind
            files.mkdir()
            env[kind] = build(files, src, {kind: payload == "owner"})
            for arm, layout in product(ARMS, LAYOUTS):
                name = f"{kind}-{arm}-{layout}"
                shutil.copy2(files / name, directory / name)
            for n, mode in product((0, 1, 4, 17, *SIZES), MODES):
                digest, length = expected(kind, n, mode)
                if n <= 17:
                    actual = run(CORE / ".lake/build/bin/nativeC", "reference", src / "workload.vive",
                                 kind, str(n), str(mode), "--fuel", "2000000")
                    assert json.loads(actual.stdout) == dict(status="ok", result=digest)
                    refs += 1
                for arm in ARMS:
                    for layout in LAYOUTS:
                        row = run(directory / f"{kind}-{arm}-{layout}", str(n), str(mode), "1")
                        assert int(row.stdout.split()[0]) == digest, (kind, n, mode, arm, layout)
                        native += 1
                    if n in SIZES:
                        row = run(files / f"{kind}-{arm}-audit", str(n), str(mode), "1")
                        counts = list(map(int, row.stderr.split()))
                        owners = length if payload == "owner" else 0
                        assert int(row.stdout.split()[0]) == digest
                        assert sum(counts[:3]) == counts[3] and counts[5] == owners
                        table.writerow((kind, n, mode, arm, *counts, owners, digest))
                        allocations += 1
    (directory / "environment.json").write_text(json.dumps(env, indent=2) + "\n")
    print(f"{native} native/stock lifetimes, {refs} Reference, {allocations} allocation histories")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cpu", type=int)
    args = ap.parse_args()
    out = args.out.resolve()
    controls(out)
    if args.cpu is not None:
        measure(out, args.cpu, list(product(KINDS, SIZES, MODES, LAYOUTS)), lambda k,n,m: expected(k,n,m)[0],
                175, modes=ARMS, seed=809493, name="shrink", per_arm_time=True)
        write_ratios(out, "shrink")
