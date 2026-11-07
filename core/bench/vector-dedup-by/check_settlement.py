"""Compare original allocations and disposal order with Rust's mutable Vec operations."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SOURCE = HERE / "projected-owners.vive"
KEY_TAG = 1 << 31


class Case(NamedTuple):
    length: int
    shape: int
    fail_call: int = 0
    fail_equal: int = 0
    fail_settle: int = 0


class Stock(NamedTuple):
    digest: int
    calls: int
    comparisons: int
    settlements: int
    releases: list[int]


def output(args, data=None):
    return subprocess.run(args, input=data, text=True, stdout=subprocess.PIPE, check=True).stdout


def tape(path, rows):
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    path.write_text(data)
    return data


def stock_cases(adjacent):
    cases = set()
    for n in (0, 1, 2, 4, 7, 11):
        for shape in range(3):
            cases.update(Case(n, shape, fail_call=i) for i in range(2 * n + 2))
            if not adjacent:
                cases.update(Case(n, shape, fail_equal=i) for i in range(n + 2))
            limit = n if adjacent else 3 * n
            cases.update(Case(n, shape, fail_settle=i) for i in range(limit + 2))
    return sorted(cases)


def setup_releases(case, denied):
    # The vector allocates first. Each successful resident allocation follows
    # in input order and must be destroyed in reverse when setup refuses.
    def tag(i):
        rank = ((i >> 1) & 3, 0, i & 1)[case.shape]
        return (rank << 8) + i + 1
    return [tag(i) for i in reversed(range(denied - 1))]


def check_mode(issuer, work, stock_exe, rust, adjacent):
    work.mkdir()
    entry = "adjacent_owners" if adjacent else "projected_owners"
    native = issuer / ".lake/build/bin/nativeC"
    (work / "unit.c").write_text(output([native, "export", SOURCE, entry, "vive_owners"]))
    cases = stock_cases(adjacent)
    inputs = tape(work / "cases.tsv", cases)
    observed = output([stock_exe, *(["--adjacent"] if adjacent else [])], inputs)
    (work / "stock.tsv").write_text(observed)
    stock = {}
    for case, line in zip(cases, observed.splitlines(), strict=True):
        digest, calls, comparisons, settlements, *releases = map(int, line.split())
        stock[case] = Stock(digest, calls, comparisons, settlements, releases)

    trials = [(case, -1) for case in cases]
    for case in cases:
        if case == Case(case.length, case.shape) and case.length:
            allocations = 1 + case.length + (0 if adjacent else stock[case].calls)
            trials.extend((case, denied) for denied in range(allocations))
    inputs = tape(work / "native.inputs", ((*case, denied) for case, denied in trials))
    profiles = {"release": ["-O3"], "fatal": ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]}
    for name, flags in profiles.items():
        exe = work / name
        output([os.environ.get("CC", "clang"), "-std=c11", *flags, *(["-DADJACENT"] if adjacent else []),
                "-I", work, "-I", issuer / "runtime", HERE / "settlement_host.c", "-o", exe])
        (work / (name + ".tsv")).write_text(output([exe], inputs))
    native_rows = (work / "release.tsv").read_text()
    assert native_rows == (work / "fatal.tsv").read_text()

    counts = dict(setup_refusals=0, projection_denials=0, key_releases=0, resident_releases=0)
    refs = []
    for index, ((case, denied), line) in enumerate(zip(trials, native_rows.splitlines(), strict=True)):
        ok, digest, attempts, *events = line.split()
        releases = [tuple(map(int, event.split(","))) for event in events]
        if 0 <= denied <= case.length:
            assert (int(ok), int(digest), int(attempts)) == (0, 0, denied + 1), (case, line)
            expected = setup_releases(case, denied)
            counts["setup_refusals"] += 1
        else:
            control = case if denied < 0 else Case(case.length, case.shape, denied - case.length)
            assert (int(ok), int(digest)) == (1, stock[control].digest), (case, denied, line)
            expected = stock[control].releases
            counts["projection_denials"] += denied >= 0
        assert [value for _, _, value in releases] == expected, (case, denied, releases)
        for allocation, size, value in releases:
            assert size == 16
            if value >= KEY_TAG:
                serial, resident = divmod(value - KEY_TAG, 256)
                assert allocation == case.length + serial
                counts["key_releases"] += 1
            else:
                resident = value & 255
                assert allocation == resident
                counts["resident_releases"] += 1
            assert 1 <= resident <= case.length
        if index % 11 == 0:
            args = (case.length, case.shape, case.fail_call, case.fail_settle) if adjacent else case
            flags = ["--deny-allocation", str(denied)] if denied >= 0 else []
            ref = json.loads(output([native, "reference", SOURCE, entry, *map(str, args), "--fuel", "500000", *flags]))
            assert ref == dict(status="ok" if int(ok) else "err", result=int(digest) if int(ok) else None)
            refs.append([(*case, denied), ref])
    (work / "reference.json").write_text(json.dumps(refs) + "\n")
    if adjacent:
        counts["comparison_refusals"] = sum(c.fail_call > 0 and stock[c].calls == c.fail_call for c in cases)
        counts["destructor_refusals"] = sum(c.fail_settle > 0 and stock[c].settlements == c.fail_settle for c in cases)
    report = dict(operation=entry, source=output(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(),
                  issuer=output(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(), rust=rust,
                  stock_cases=len(cases), native_schedules=len(trials), reference=len(refs), **counts)
    (work / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(entry, len(cases), "Rust cases and", len(trials), "native schedules passed")


def check_refusals(issuer, work):
    work.mkdir()
    bins = issuer / ".lake/build/bin"
    module = os.path.relpath(CORE / "std/vector_dedup_by.vive", work)
    source = SOURCE.read_text().replace("../../std/vector_dedup_by.vive", module)
    edits = {
        "missing-adjacent-predicate": ("bind same_vector_dedup_items<KeyProjection,KeyedResident> next_rank", "",
                                       "no implementation"),
        "implicit-adjacent-resident-drop": ("vector_dedup_by_with_settlement<KeyProjection,KeyCleanup,KeyedResident> vec projection cleanup",
                                           "vector_dedup_by_with<KeyProjection,KeyedResident> vec projection",
                                           "no implicit disposer"),
        "missing-equality": ("bind equal_vector_dedup_keys<KeyCleanup,TemporaryKey> equal_temporary", "",
                             "no implementation"),
        "missing-key-settlement": ("bind settle_vector_dedup_value<KeyCleanup,TemporaryKey> release_temporary", "",
                                   "no implementation"),
        "missing-resident-settlement": ("bind settle_vector_dedup_value<KeyCleanup,KeyedResident> release_duplicate", "",
                                        "no implementation"),
        "nonstructural-key": ("vector_dedup_by_key_with_policy<KeyProjection,KeyCleanup,KeyedResident,TemporaryKey> vec projection cleanup",
                              "vector_dedup_by_key<KeyProjection,KeyedResident,TemporaryKey> vec projection",
                              "does not satisfy the key bound"),
    }
    observed = {}
    for case, (old, new, reason) in edits.items():
        assert source.count(old) == 1, case
        path = work / (case + ".vive")
        path.write_text(source.replace(old, new))
        queries = {"check": [bins / "vive", "check", path],
                   "reference": [bins / "nativeC", "reference", path, "main"],
                   "export": [bins / "nativeC", "export", path, "main", "vive_case"]}
        for role, command in queries.items():
            result = subprocess.run(command, capture_output=True, text=True)
            assert result.returncode and reason in result.stderr.lower(), (case, role, result.stderr)
            observed[case + "-" + role] = result.stderr.strip()
    (work / "qualification.json").write_text(json.dumps(observed, indent=2) + "\n")
    print(len(observed), "concrete ownership checks refused the invalid buyer")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--issuer", type=Path, default=CORE)
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    rustc = os.environ.get("RUSTC", "rustc")
    version = output([rustc, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 "), version
    output([rustc, "--edition=2021", "-O", HERE / "projected_stock.rs", "-o", out / "stock"])
    output([args.issuer.resolve() / ".lake/build/bin/vive", "check", SOURCE])
    for mode in ("projected", "adjacent"):
        check_mode(args.issuer.resolve(), out / mode, out / "stock", version, mode == "adjacent")
    check_refusals(args.issuer.resolve(), out / "custody")
