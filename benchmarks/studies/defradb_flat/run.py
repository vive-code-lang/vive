"""Compare the original DefraDB Flat engine and its prepared ranking streams."""
import argparse
import gzip
import json
import os
from pathlib import Path
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "891a340f1"
ARMS = ("stock", "guarded", "cpp", "composed", "fused")
MASK = 2**64 - 1
CASES = [("rank", 8, k) for k in (8, 64)] + [("engine", d, k) for d in (8, 128) for k in (8, 64)]


def corpus(dimensions):
    with gzip.open(HERE / f"scores-{dimensions}.tsv.gz", "rt") as source:
        return [(int(node), int(bits, 16)) for node, bits in (line.split() for line in source)]


def expected(rows, k):
    def key(row):
        node, bits = row
        total = ~bits & MASK if bits >> 63 else bits ^ (1 << 63)
        return total, node
    h = 7
    for node, bits in sorted(rows, key=key)[:k]:
        h = ((h * 33 + node) * 33 + bits) & MASK
    return h


def summarize(rows):
    groups = {}
    for row in rows:
        cell = row["scope"], row["dimensions"], row["k"]
        groups.setdefault(cell, {}).setdefault(row["block"], {})[row["arm"]] = row["ns"] / row["calls"]
    results = []
    for (scope, dims, k), samples in groups.items():
        per_arm = {arm: statistics.median(sample[arm] for sample in samples.values()) for arm in ARMS}
        paired = {arm: statistics.median(sample["fused"] / sample[arm] for sample in samples.values()) for arm in ARMS[:-1]}
        results.append({"scope": scope, "dimensions": dims, "k": k, "blocks": len(samples),
                        "ns_per_query": per_arm, "paired_fused_over": paired})
    return results


def checked_row(scope, dimensions, k, arm, calls, block, raw, digest):
    ns, value = map(int, raw.split())
    if value != (calls * digest) & MASK:
        raise ValueError(f"{scope}/{dimensions}d/k{k}/{arm} returned the wrong neighbor digest")
    return dict(scope=scope, dimensions=dimensions, k=k, arm=arm, calls=calls, block=block, ns=ns, checksum=value)


def archived(cases):
    blob = subprocess.check_output(["git", "-C", ROOT, "show", f"{REVISION}:core/bench/heap-topk/results/timing.jsonl.gz"])
    rows = []
    digests = {(d, k): expected(corpus(d), k) for _, d, k in cases}
    for line in gzip.decompress(blob).splitlines():
        event = json.loads(line)
        if event["stage"] != "full":
            continue
        scope, _, dims, k, _ = event["case"]
        if (scope, dims, k) in cases:
            if event["status"] != 0:
                raise ValueError(f"archived child failed in {event['argv']}")
            rows.append(checked_row(scope, dims, k, event["arm"], event["reps"], event["block"], event["stdout"],
                                    digests[dims, k]))
    return rows


def fresh(exe, cases, blocks, calls, check_only):
    def invoke(*args):
        return subprocess.check_output([str(exe), *map(str, args)], text=True)
    invoke("edges")
    digests = {}
    for dims in {dims for _, dims, _ in cases}:
        saved = corpus(dims)
        emitted = [(int(node), int(bits, 16)) for node, bits in
                   (line.split() for line in invoke("dump", "stock", 4096, dims, 0, "euclidean", 1).splitlines())]
        if saved != emitted:
            raise ValueError(f"Flat produced a different {dims}-dimensional admitted score stream")
        for k in (8, 64):
            digests[dims, k] = expected(saved, k)
    rows = []
    for scope, dims, k in cases:
        digest = digests[dims, k]
        if scope == "engine":
            checked_row(scope, dims, k, "db-original", 1, 0, invoke(scope, "db-original", 4096, dims, k, "euclidean", 1), digest)
        for block in range(1 if check_only else blocks):
            order = ARMS[block % len(ARMS):] + ARMS[:block % len(ARMS)]
            for arm in order:
                count = 1 if check_only else calls
                raw = invoke(scope, arm, 4096, dims, k, "euclidean", count)
                rows.append(checked_row(scope, dims, k, arm, count, block, raw, digest))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--exe", type=Path, help="five-arm ranked executable from the pinned component build")
    mode.add_argument("--archived", action="store_true", help="recompute the retained ten-block cohort")
    parser.add_argument("--scope", choices=("both", "rank", "engine"), default="both")
    parser.add_argument("--blocks", type=int, default=3)
    parser.add_argument("--calls", type=int, default=4)
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    exe = args.exe or (Path(os.environ["VIVE_FLAT_BENCH"]) if "VIVE_FLAT_BENCH" in os.environ else None)
    archive = args.archived or exe is None
    if args.blocks < 1 or args.calls < 1:
        parser.error("--blocks and --calls must be positive")
    cases = [case for case in CASES if args.scope in ("both", case[0])]
    rows = archived(cases) if archive else fresh(exe.resolve(), cases, args.blocks, args.calls, args.check_only)
    result = dict(source="archived native observations" if archive else "fresh native observations",
                  revision=REVISION, defradb_revision="76e33a06a85d4e5108a59f2aac92070df70e51de",
                  input_nodes=4096, admitted_neighbors=3084,
                  results=[] if args.check_only else summarize(rows), samples=rows)
    if args.out:
        args.out.write_text(json.dumps(result, indent=2) + "\n")
    else:
        print(json.dumps({**result, "samples": len(rows)}, indent=2))


if __name__ == "__main__":
    main()
