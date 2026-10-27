"""Compare native tree counts with an independent one-token scheduler and summarize paired checks."""
import argparse
import csv
from functools import cache
import math
from pathlib import Path
from statistics import median, quantiles


def programs(shape, k):
    send = lambda q: ("send", q)
    recv = lambda q: ("receive", q)
    release = ("release", 0)
    if shape == "handoff":
        return [[send(5)], [recv(5), release]] + [[] for _ in range(k)]
    if shape in ("race", "distinct"):
        last = 5 if shape == "race" else 7
        return [[send(5), recv(6), send(last)], [recv(5), send(6)], [recv(last), release]]
    if shape == "chain":
        return [[send(0)]] + [[recv(i), send(i + 1)] for i in range(k)] + [[recv(k), release]]
    if shape == "pool":
        return [[send(5), recv(6)] * k + [release]] + [[recv(5), send(6)] for _ in range(k)]
    raise ValueError(shape)


@cache
def model(shape, k, keep_exits):
    jobs = programs(shape, k)
    budget = sum(len(job) + 1 for job in jobs)

    @cache
    def visit(pcs, owner, fuel):
        # A program counter at its length has finished its instructions. One
        # more step in the physical machine records that worker's actual exit.
        if owner == ("cleanup", 0) and all(pc >= len(job) + keep_exits for pc, job in zip(pcs, jobs)):
            return (1, 1, 0, 0, 0)
        if fuel == 0:
            return (1, 0, 0, 0, 1)
        counts = [1, 0, 0, 0, 0]
        for a, (pc, job) in enumerate(zip(pcs, jobs)):
            task = ("task", a)
            next_owner = owner
            if pc >= len(job):
                if not keep_exits or pc > len(job):
                    continue
                fault = owner == task
            else:
                op, box = job[pc]
                if op == "receive":
                    if owner != ("mailbox", box):
                        continue
                    next_owner, fault = task, False
                else:
                    next_owner = ("mailbox", box) if op == "send" else ("cleanup", 0)
                    fault = owner != task
            if fault:
                child = (1, 0, 0, 1, 0)
            else:
                next_pcs = pcs[:a] + (pc + 1,) + pcs[a + 1:]
                child = visit(next_pcs, next_owner, fuel - 1)
            counts = [a + b for a, b in zip(counts, child)]
        if counts[0] == 1:
            counts[2] = 1
        return tuple(counts)

    answer = visit((0,) * len(jobs), ("task", 0), budget)
    if shape == "pool" and not keep_exits:
        assert answer[1] == math.factorial(k)
    if shape == "handoff" and keep_exits:
        assert answer[1] == 4 * math.factorial(5 + k) // math.factorial(5)
    return answer


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("table", type=Path)
args = parser.parse_args()
groups = {}
with args.table.open() as data:
    for row in csv.DictReader(data, delimiter="\t"):
        shape, k, method, block = row["shape"], int(row["size"]), row["method"], int(row["block"])
        expected = model(shape, k, method == "reference")
        actual = tuple(int(row[col]) for col in ("nodes", "finished", "stranded", "failed", "exhausted"))
        assert expected == actual and (row["accepted"] == "true") == (actual[1] > 0 and sum(actual[2:]) == 0)
        block_times = groups.setdefault((shape, k), {}).setdefault(method, {})
        assert int(row["id"]) == (0, 19, 1000003)[block % 3] and block not in block_times
        block_times[block] = int(row["checker_ns"])

print("shape\tsize\tmethod\tmedian_us\tpaired_to\tmedian_ratio\tq25\tq75\twins")
for (shape, k), methods in groups.items():
    for method in ("reference", "reduced", "cached"):
        if method not in methods:
            continue
        times = methods[method]
        assert set(times) == set(range(12))
        baselines = [b for b in ("reference", "reduced") if b in methods and
                     ("reference", "reduced", "cached").index(b) < ("reference", "reduced", "cached").index(method)]
        for base in baselines or [None]:
            cells = [shape, str(k), method, f"{median(times.values()) / 1000:.3f}"]
            if base:
                ratios = [times[b] / methods[base][b] for b in sorted(times)]
                q1, _, q3 = quantiles(ratios, n=4, method="inclusive")
                cells += [base, f"{median(ratios):.6f}", f"{q1:.6f}", f"{q3:.6f}",
                          str(sum(value < 1 for value in ratios))]
            print("\t".join(cells))
