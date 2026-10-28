"""Replay per-arm calibration and paired timings of the empty-destructor experiment."""
import argparse
import csv
import gzip
from itertools import permutations, product
import json
from math import ceil
from pathlib import Path
from statistics import median, quantiles

from compare import KINDS, MODES, model
from paired_lifecycle import LAYOUTS, SIZES

ARMS = ("original", "guarded", "rust")
PAIRS = (("guarded", "original"), ("original", "rust"), ("guarded", "rust"))


def read(path):
    stream = path.open() if path.is_file() else gzip.open(str(path) + ".gz", "rt")
    with stream:
        return [json.loads(line) for line in stream]


def replay(path):
    protocol = json.loads((path / "strategies-protocol.json").read_text())
    cases = set(product(KINDS, SIZES, MODES, LAYOUTS))
    orders = list(map(list, permutations(ARMS)))
    assert protocol["orders"] == orders and protocol["seed"] == 809451
    assert protocol["target_ms"] == 175 and protocol["calibration"] == "equal target time per arm"
    assert set(map(tuple, protocol["cases"])) == cases
    subjects = read(path / "strategies-samples.jsonl")
    by = {r["pid"]: r for r in subjects}
    assert len(by) == len(subjects)
    pilots = {}
    for r in subjects:
        case = tuple(r["case"])
        value, elapsed = map(int, r["stdout"].split())
        assert r["status"] == 0 and not r["stderr"] and r["affinity"] == [protocol["cpu"]]
        assert value == model(case[1], case[2])[0] * r["repeats"] % (1 << 64)
        assert elapsed == r["elapsed_ns"]
        if r["phase"] == "pilot":
            pilots.setdefault((case, r["arm"]), []).append(r)
    assert set(pilots) == set(product(cases, ARMS))
    repeats = {}
    for key, (first, second) in pilots.items():
        count = max(1, ceil(45_000_000 / first["elapsed_ns"]))
        assert first["repeats"] == 1 and second["repeats"] == count
        repeats[key] = max(1, ceil(175_000_000 * count / second["elapsed_ns"]))
    groups = read(path / "strategies-groups.jsonl")
    active, full, admitted = {}, [], []
    for group in groups:
        case, i = tuple(group["case"]), group["block"]
        triple = [by[p] for p in group["pids"]]
        full.extend(group["pids"])
        assert [r["arm"] for r in triple] == group["order"] == orders[i]
        assert all(tuple(r["case"]) == case and r["phase"] == "full" and r["block"] == i
                   and r["repeats"] == repeats[case, r["arm"]] for r in triple)
        assert group["accepted"] == all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in triple)
        if group["accepted"]:
            assert (case, i) not in active
            admitted.extend(triple)
            active[case, i] = {r["arm"]: r["elapsed_ns"] / r["repeats"] for r in triple}
    assert len(set(full)) == len(full) and set(full) == {r["pid"] for r in subjects if r["phase"] == "full"}
    assert set(active) == set(product(cases, range(6)))
    with (path / "strategies-ratios.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    compared = {}
    for r in rows:
        case = r["kind"], int(r["n"]), int(r["mode"]), r["layout"]
        a,b = r["arm"],r["relative_to"]
        samples = [active[case,i] for i in range(6)]
        q = quantiles([s[a] / s[b] for s in samples], n=4, method="inclusive")
        assert int(r["blocks"]) == 6
        assert [r[k] for k in ("q25", "median", "q75")] == [f"{x:.5f}" for x in q]
        assert [int(r[k]) for k in ("arm_ns", "other_ns")] == [round(median(s[k] for s in samples)) for k in (a,b)]
        assert (case,(a,b)) not in compared
        compared[case,(a,b)] = q
    assert set(compared) == set(product(cases, PAIRS))
    selected = []
    for k,n,m in product(KINDS,SIZES,MODES):
        left,right = [compared[(k,n,m,layout),PAIRS[0]] for layout in LAYOUTS]
        gain = max(left[1],right[1]) <= .95 and max(left[2],right[2]) < 1
        loss = min(left[1],right[1]) >= 1.05 and min(left[0],right[0]) > 1
        selected.append(dict(kind=k,n=n,mode=m,clock_first=left,kernel_first=right,
                             result="gain" if gain else "loss" if loss else "neither"))
    return (dict(cells=len(cases),rows=len(rows),calibrations=len(repeats),attempts=len(groups),
                 accepted=len(active),admitted_subjects=len(admitted),subjects=len(subjects),
                 min_cpu_wall=min(r["cpu_wall"] for r in admitted),
                 max_sibling_ticks=max(r["sibling_ticks"] for r in admitted)),selected)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("data", type=Path, nargs="?", default=Path(__file__).with_name("results"))
    data = args.parse_args().data
    report, choices = replay(data)
    if (data / "qualification.json").is_file():
        retained = json.loads((data / "qualification.json").read_text())
        assert all(retained[key] == value for key, value in report.items())
        assert json.loads((data / "selection.json").read_text()) == choices
    print(json.dumps(dict(report=report,selection=choices), indent=2))
