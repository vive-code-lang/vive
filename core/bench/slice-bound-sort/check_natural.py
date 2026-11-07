"""Exercise natural mutable slice ordering with mandatory boxed residents and stock Rust."""
import argparse
import json
import os
from pathlib import Path

from check_owners import reference_fixture, resident_rank
from check_select_owners import image
from check_words import CORE, HERE, run


def cases():
    for n in (0, 1, 2, 7, 16, 17, 33, 65, 129):
        for cut in sorted({0, n // 2, n, n + 1}):
            for side in (0, 1):
                length = (cut if side == 0 else n - cut) if cut <= n else 0
                for shape in range(5):
                    yield n, cut, side, shape, 5, 0
                    yield n, cut, side, shape, 6, 0
                    for rank in sorted({0, length // 2, max(0, length - 1), length}):
                        yield n, cut, side, shape, 7, rank


def check_order(case, ids, ok):
    n, cut, side, shape, operation, rank = case
    original = list(range(1, n + 1))
    assert sorted(ids) == original
    first, last = (0, cut) if side == 0 else (cut, n)
    valid = cut <= n and (operation != 7 or rank < last - first)
    assert valid == ok
    if not valid:
        assert ids == original
        return
    assert ids[:first] == original[:first] and ids[last:] == original[last:]
    child = ids[first:last]
    key = lambda tag: resident_rank(n, shape, tag)
    ordered = sorted(original[first:last], key=key)
    if operation == 5:
        assert child == ordered
    elif operation == 6:
        assert list(map(key, child)) == list(map(key, ordered))
    else:
        pivot = key(child[rank])
        assert pivot == key(ordered[rank])
        assert all(key(tag) <= pivot for tag in child[:rank])
        assert all(key(tag) >= pivot for tag in child[rank + 1:])


def tape(path, rows):
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    path.write_text(data)
    return data


def qualify(issuer, out):
    out.mkdir()
    source = HERE / "owners.vive"
    native = issuer / ".lake/build/bin/nativeC"
    joined = run([issuer / ".lake/build/bin/vive", "check", source]).strip()
    (out / "unit.c").write_text(run([native, "export", source, "natural_residents", "vive_natural",
                                    "--trust-foreign-module", source]))
    rust = os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    stock = out / "stock"
    run([rust, "--edition=2021", "-O", HERE / "owner_stock.rs", "-o", stock])
    rows = list(cases())
    data = tape(out / "cases.tsv", rows)
    oracle = run([stock, "natural"], data)
    (out / "stock.tsv").write_text(oracle)
    for profile, flags in (("release", ["-O3"]),
                           ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])):
        exe = out / profile
        run([os.environ["CC"], *flags, "-DNATURAL_ORDER", "-DSTABLE", "-std=c11",
             "-I", out, "-I", issuer / "runtime", HERE / "owner_host.c", "-o", exe])
        (out / (profile + ".tsv")).write_text(run([exe], data))
    raw = (out / "release.tsv").read_bytes()
    assert raw == (out / "fatal.tsv").read_bytes()
    refs, scratch, expected_stable = [], [], {}
    stats = {name: {"success": 0, "invalid": 0, "original_owners": 0} for name in ("stable", "unstable", "nth")}
    for case, line, gold in zip(rows, raw.decode().splitlines(), oracle.splitlines(), strict=True):
        n, cut, side, shape, operation, rank = case
        digest, attempts, *events = line.split()
        handles = [tuple(map(int, event.split(":"))) for event in reversed(events)]
        assert len({allocation for allocation, _ in handles}) == n
        ids = [tag for _, tag in handles]
        ok = int(digest) == image(8, ids)
        assert ok or int(digest) == image(7, ids)
        stock_ok, *stock_ids = map(int, gold.split())
        assert ok == bool(stock_ok)
        check_order(case, stock_ids, ok)
        check_order(case, ids, ok)
        if operation == 5:
            assert ids == stock_ids
            if int(attempts) == 2 and n in (33, 65) and cut == n and side == 0:
                scratch.append(case)
                expected_stable[case] = ids
        else:
            assert int(attempts) == 0
        fact = stats[("stable", "unstable", "nth")[operation - 5]]
        fact["success" if ok else "invalid"] += 1
        fact["original_owners"] += n
        if n in (2, 17, 33) and cut in (n, n + 1) and side == 0 and shape in (2, 3, 4):
            refs.append(("natural_residents", *case, 1, digest))
    plain = reference_fixture(source, out)
    tape(out / "reference.tsv", refs)
    observed = run(["lean", "--run", HERE / "Reference.lean", plain, out / "reference.tsv"]).strip()
    denied_refs = []
    assert scratch
    for rejected in (0, 1):
        inputs = tape(out / ("fallback-" + str(rejected) + ".inputs"), scratch)
        native_results = []
        for profile in ("release", "fatal"):
            result = run([out / profile, str(rejected)], inputs)
            (out / ("fallback-" + str(rejected) + "-" + profile + ".tsv")).write_text(result)
            native_results.append(result)
        assert native_results[0] == native_results[1]
        for case, line in zip(scratch, native_results[0].splitlines(), strict=True):
            digest, attempts, index, *events = line.split()
            ids = [int(event.split(":")[1]) for event in reversed(events)]
            assert ids == expected_stable[case] and int(digest) == image(8, ids)
            assert int(attempts) == rejected + 1
            if case[0] == 33:
                denied_refs.append(("natural_residents", *case, index, 1, digest))
    tape(out / "fallback-reference.tsv", denied_refs)
    fallback = run(["lean", "--run", HERE / "Reference.lean", plain, out / "fallback-reference.tsv", "deny"]).strip()
    report = dict(source=run(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(),
                  issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(), checked=joined, rust=version,
                  histories=len(rows), by_operation=stats, reference=observed,
                  scratch_denials=2*len(scratch), scratch_reference=fallback)
    (out / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--issuer", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    qualify(args.issuer, args.out)
