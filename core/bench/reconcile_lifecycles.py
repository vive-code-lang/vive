"""Reconstruct paired lifecycle samples from saved native dispatch records."""
from collections import Counter, defaultdict
import csv
from datetime import datetime, timezone
import gzip
import itertools
import json
from pathlib import Path
import random
import statistics


def table(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def reconcile(root, modes, apps, initial, oracle, owner_count, target_ms=180):
    rows = table(root / "timings.tsv")
    audit = table(root / "allocations.tsv")
    cases = [(kind, n, mode) for kind, mode in modes for n in (4096, 65536)]
    assert len(audit) == len(cases) * len(apps)
    assert {(r["case"], int(r["n"]), int(r["mode"]), r["app"]) for r in audit} == {
        (*cell, arm) for cell in cases for arm in apps}
    for row in audit:
        cell = row["case"], int(row["n"]), int(row["mode"])
        assert int(row["digest"]) == oracle(*cell)
        assert int(row["size16"]) == owner_count(*cell)
        assert int(row["frees"]) == int(row["allocations"]) == sum(
            int(row[k]) for k in ("malloc", "calloc", "initial_realloc"))

    with gzip.open(root / "dispatch.jsonl.gz", "rt") as stream:
        events = [json.loads(line) for line in stream]
    driver, *pairs, done = events
    assert driver["event"] == "driver" and done["event"] == "driver_exit" and done["status"] == 0
    assert len(pairs) == 2 * len(cases) * len(apps) * 26
    starts, stops = pairs[::2], pairs[1::2]
    children = iter(zip(starts, stops, strict=True))

    def child(cell, arm, reps):
        start, end = next(children)
        assert start["event"] == "launch" and end["event"] == "output"
        assert start["pid"] == end["pid"] and start["ns"] <= end["ns"] and start["mask"] == [32]
        assert end["stderr"] == "" and end["status"] == 0
        kind, n, mode = cell
        exe, *args = start["argv"]
        assert Path(exe).name == f"{kind}-{arm}" and args == list(map(str, (n, mode, reps)))
        digest, elapsed = map(int, end["stdout"].split())
        assert digest == (oracle(*cell) * reps) % 2**64 and elapsed > 0
        return elapsed

    target = target_ms * 1_000_000
    rng = random.Random(20261026)
    orders, counts = {}, {}
    ceil = lambda x, y: (x + y - 1) // y
    for cell in cases:
        fast = min(child(cell, arm, initial) for arm in apps)
        probe = max(initial, ceil(30_000_000 * initial, fast))
        steady = min(child(cell, arm, probe) for arm in apps)
        counts[cell] = max(1, ceil(target * initial, fast), ceil(target * probe, steady))
        cycle = list(itertools.permutations(apps))
        orders[cell] = []
        for _ in range(24 // len(cycle)):
            rng.shuffle(cycle)
            orders[cell].extend(cycle)
        assert set(Counter(orders[cell]).values()) == {24 // len(cycle)}
    ratios = defaultdict(list)
    intervals = []
    assert len(rows) == 24 * len(cases) * len(apps)
    saved = iter(rows)
    for block in range(24):
        rng.shuffle(cases)
        for cell in cases:
            reps = counts[cell]
            elapsed = {}
            for pos, arm in enumerate(orders[cell][block]):
                ns = child(cell, arm, reps)
                row = next(saved)
                expected = (block, *cell, pos, arm, 32, reps, ns, oracle(*cell))
                assert tuple(row.values()) == tuple(map(str, expected))
                intervals.append(ns)
                elapsed[arm] = ns
            for arm in apps[1:]:
                ratios[(*cell, arm)].append(elapsed["vive"] / elapsed[arm])
    assert next(children, None) is None
    with (root / "ratios.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "n", "mode", "arm", "q1", "median", "q3"))
        for key in sorted(ratios, key=lambda k: (*k[:-1], apps.index(k[-1]))):
            writer.writerow((*key, *statistics.quantiles(ratios[key], method="inclusive")))
    utc = lambda ns: datetime.fromtimestamp(ns / 1e9, timezone.utc).isoformat(timespec="microseconds")
    pilots = 2 * len(cases) * len(apps)
    print("driver", utc(driver["ns"]), utc(done["ns"]))
    print("native children", utc(starts[0]["ns"]), utc(stops[-1]["ns"]))
    print("full native children", utc(starts[pilots]["ns"]), utc(stops[-1]["ns"]))
    print(f"{len(cases)} cells, {len(rows)} full, {pilots} pilots, {len(audit)} allocation rows")
    print(f"{min(intervals)/1e6:.3f} to {max(intervals)/1e6:.3f} ms; "
          f"{sum(ns < target for ns in intervals)} below target, "
          f"{sum(ns < 100_000_000 for ns in intervals)} below 100 ms")
