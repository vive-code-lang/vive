"""Check the order of shared comparisons and explicit disposal against Rust Vec::dedup_by."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from vector_replay import replay, schedule

CORE = HERE.parents[1]


def run(args):
    return subprocess.check_output(args, text=True)


def check_refusals(bins, out):
    results = {}
    cases = (
        ("rejected-shared-resident", "dedup_cost", [0, 0, 1, 0], "has a live read span or reference"),
        ("rejected-shared-disposal", "shared_history", [0, 0, 0, 0, 0, 0], "has no implicit disposer"),
    )
    for name, entry, words, cause in cases:
        source = HERE / (name + ".vive")
        queries = {
            "check": [bins / "vive", "check", source],
            "reference": [bins / "nativeC", "reference", source, entry, *map(str, words)],
            "export": [bins / "nativeC", "export", source, entry, "vive_rejected"],
        }
        for role, command in queries.items():
            check = subprocess.run(command, capture_output=True, text=True)
            if check.returncode == 0 or cause not in check.stderr:
                raise AssertionError((name, role, check.returncode, check.stderr))
            results[name + "-" + role] = check.stderr.strip()
    (out / "refusals.json").write_text(json.dumps(results, indent=2) + "\n")
    return len(results)


def scenarios():
    for n in (0, 1, 2, 5, 7, 12):
        for shape in range(5):
            for compare in range(n + 2):
                for dispose in range(n + 2):
                    if n <= 7 or not (compare and dispose):
                        yield n, shape, compare, dispose


def main():
    issuer, out = map(Path, sys.argv[1:])
    out.mkdir()
    bins = issuer / ".lake/build/bin"
    source = HERE / "shared-owners.vive"
    (out / "checked.txt").write_text(run([bins / "vive", "check", source]))
    (out / "unit.c").write_text(run([bins / "nativeC", "export", source, "shared_history", "vive_shared_history"]))
    rustc = os.getenv("RUSTC", "rustc")
    version = run([rustc, "--version"]).strip()
    if not version.startswith("rustc 1.88.0 "):
        raise ValueError("This qualification uses Rust 1.88.0, found " + version)
    run([rustc, "--edition=2021", HERE / "shared_stock.rs", "-o", out / "stock"])
    cases = list(scenarios())
    scenarios_file = schedule(out / "scenarios.tsv", cases)
    stock = replay([out / "stock"], scenarios_file, out / "rust.tsv").read_text()
    trials = []
    expected = []
    comparisons = disposals = 0

    for case, line in zip(cases, stock.splitlines(), strict=True):
        n, shape, compare, dispose = case
        stats, survivors, events, releases = [
            list(map(int, part.split())) for part in line.split("|")
        ]
        ok, count, settled = stats
        comparisons += not ok and count == compare
        disposals += not ok and settled == dispose and not (count == compare)
        total = (((ok << 16 | len(survivors)) << 16 | count) << 16) | settled
        allocations = n + 2 if n else 0
        def add(query, index, denied, value, success, attempts, drops):
            trials.append((*case, query, index, denied))
            expected.append((success, value, attempts, [(v + 1, 16, v) for v in drops]))
        add(0, 0, -1, total, True, allocations, releases)
        for query, words in [(1, survivors), (2, events)]:
            for index, value in enumerate([*words, 0]):
                add(query, index, -1, value, True, allocations, releases)
        if not compare and not dispose:
            for denied in range(allocations):
                add(0, 0, denied, 0, False, denied + 1, reversed(range(1, max(1, denied - 1))))
    inputs = schedule(out / "native.inputs", trials)
    for name, flags in [
        ("release", ["-O3"]),
        ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]),
    ]:
        exe = out / name
        run([os.getenv("CC", "clang"), "-std=c11", *flags, "-I", out, "-I", issuer / "runtime",
             "-I", CORE / "bench/owned-vector", HERE / "shared_host.c", "-o", exe])
        actual = replay([exe], inputs, out / (name + ".tsv")).read_text()
        for trial, spec, row in zip(trials, expected, actual.splitlines(), strict=True):
            ok, value, attempts, *drops = row.split()
            got = int(ok), int(value), int(attempts), [tuple(map(int, d.split(","))) for d in drops]
            if got != spec:
                raise AssertionError((name, trial, got, spec))
    references = {}
    selected = set(range(0, len(trials), max(1, len(trials) // 51)))
    selected.update(i for i, q in enumerate(trials) if q[0] == 5 and q[1] == 3 and q[6] >= 0)
    for i in sorted(selected):
        args = trials[i]
        denied = args[-1]
        flags = ["--deny-allocation", str(denied)] if denied >= 0 else []
        value = json.loads(run([bins / "nativeC", "reference", source, "shared_history",
                                *map(str, args[:-1]), "--fuel", "500000", *flags]))
        ok, result, *_ = expected[i]
        if value != {"status": "ok" if ok else "err", "result": result if ok else None}:
            raise AssertionError((args, value))
        references[i] = [args, value]
    (out / "reference.json").write_text(json.dumps(references) + "\n")
    summary = dict(source=run(["git", "-C", HERE, "rev-parse", "HEAD"]).strip(),
                   admission_refusals=check_refusals(bins, out),
                   issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(), rust=version,
                   histories=len(cases), native_per_profile=len(trials), reference=len(references),
                   allocator_refusals=sum(q[-1] >= 0 for q in trials),
                   comparison_refusals=comparisons, disposal_refusals=disposals)
    (out / "qualification.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(summary)


if __name__ == "__main__":
    main()
