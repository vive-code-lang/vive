"""Reconcile retained allocation, instruction and timing evidence for hash studies."""
import csv
from importlib import import_module
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[4] / "core"
BENCH = CORE / "bench"
sys.path.insert(0, str(CORE))

TIMING = {"hash-storage", "hash-storage/region", "hash-resize", "hash-drain", "sparse-empty-drop"}
ALLOCATIONS = {
    "owned-collections": [BENCH / "owned-collections/allocations.tsv"],
    "set-diagnostics": [BENCH / "owned-collections/set-diagnostics" / name for name in
                        ("growth-allocations.tsv", "shuffled-allocations.tsv", "borrowed-release/allocations.tsv")],
    "borrowed-hash": [BENCH / "borrowed-hash/results/allocations.tsv"],
    "map-entry": [BENCH / "map-entry/results/allocations.tsv"],
    "map-iteration": [BENCH / "map-iteration/results/allocations.tsv"],
    "set-algebra": [BENCH / "set-algebra/results/allocations.tsv"],
    "hash-set-replace": [BENCH / "hash-set-replace/results" / name for name in ("allocations.tsv", "spare-allocations.tsv")],
    "set-iteration": [HERE / "set_iteration/allocations.tsv"],
}


def payload_count(study, kind, n, mode):
    if study in ("owned-collections", "set-diagnostics"):
        return import_module("bench.owned-collections.oracle").expected_payloads("set" if study == "set-diagnostics" else kind, n)
    if study == "borrowed-hash":
        return (3 if kind == "borrowed_map" else 2) * n
    if study == "map-entry":
        return import_module("bench.map-entry.measure").payloads(kind, n)
    if study == "map-iteration":
        return n if kind == "iter_owners" else None
    if study == "set-algebra":
        return 2 * n
    if study == "hash-set-replace":
        return (n if mode == 0 else 2 * n) if kind == "replace_owner" else None
    if study == "set-iteration":
        return (n + (n - (n + 3) // 4 if mode >= 2 else 0)) if kind == "set_owners" else 0
    raise ValueError(study)


def allocation_rows(study, path):
    with path.open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    seen, digests = set(), {}
    for row in rows:
        kind = row.get("case", row.get("kind", "set"))
        n = int(row.get("n", row.get("records", 0)))
        mode = int(row.get("mode", row.get("reserved", 0)))
        key = (kind, n, mode)
        app = row.get("app", row.get("arm"))
        assert (*key, app) not in seen, (path, key, app)
        seen.add((*key, app))
        total = int(row["allocations"]) if "allocations" in row else sum(int(row[k]) for k in ("malloc", "calloc", "initial_realloc"))
        assert total == int(row["frees"]), (path, key, app, "unbalanced allocation/free")
        if study == "set-iteration":
            assert int(row["resizes"]) == 0, (path, key, app, "reserved scan resized")
        expected = payload_count(study, kind, n, mode)
        if expected is not None:
            counter = next(k for k in ("16_byte_allocations", "size16", "sixteen_byte", "actual_16", "payload_allocations") if k in row)
            assert int(row[counter]) == expected, (path, key, app, counter, row[counter], expected)
        if "digest" in row:
            assert digests.setdefault(key, row["digest"]) == row["digest"], (path, key, app, "unequal outputs")
    return {"table": str(path.relative_to(CORE.parent)), "records": len(rows), "arms": sorted({r[-1] for r in seen})}


def instructions(study):
    mutable = study == "map-mut"
    path = BENCH / study / "results" / ("instructions.tsv" if mutable else "clang-filter.tsv")
    regions = {"vive": ("vive_whole", "vive_mutation"), "rust": ("rust_whole", "rust_mutation"),
               "cpp": ("cpp_whole", "cpp_mutation")} if mutable else {
                   "vive": ("vive_whole_Ir", "vive_filter_Ir"), "cpp": ("clang_whole_Ir", "clang_filter_Ir")}
    with path.open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    for row in rows:
        for whole, region in regions.values():
            assert 0 < int(row[region]) <= int(row[whole]), (path, row)
    return {"table": str(path.relative_to(CORE.parent)), "records": len(rows), "scopes": regions}


def main(study):
    if study in TIMING:
        script = BENCH / study / "replay.py"
        sys.path.insert(0, str(script.parent))
        sys.argv = [str(script), *sys.argv[2:]]
        runpy.run_path(str(script), run_name="__main__")
    elif study in ALLOCATIONS:
        print(json.dumps([allocation_rows(study, path) for path in ALLOCATIONS[study]], indent=2))
    else:
        print(json.dumps(instructions(study), indent=2))


if __name__ == "__main__":
    main(sys.argv[1])
