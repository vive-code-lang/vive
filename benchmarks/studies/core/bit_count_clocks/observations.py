"""Reconcile the three original native clocks at their actual placement and call counts."""
import csv
from functools import cache
import gzip
from pathlib import Path
import runpy
import statistics

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ORIGINAL = ROOT / "core/bench/optimizer/bit-counts"
ARMS = ("parent", "candidate", "rust", "cpp")
HOSTS = ("clang-18", "gcc-13")
PADS = (0, 16, 32)
MODES = {"prototype": ("small", "wide", "ties", "mixed"), "ebml": ("small", "wide", "ties", "mixed"),
         "unary": ("short", "long", "truncated", "mixed")}
TABLE = {"prototype": "ebml-prototype-cells.tsv", "ebml": "ebml-cells.tsv", "unary": "unary-cells.tsv"}
MASK = (1 << 64) - 1


@cache
def original(name, suite):
    with gzip.open(HERE / "inputs" / (name + ".tsv.gz"), "rt") as source:
        return [r for r in csv.DictReader(source, delimiter="\t") if r["suite"] == suite]


@cache
def expected(suite, mode, calls):
    if suite == "unary":
        cycle = []
        for k in range(256):
            i = k * 173 & 255
            variant = (i * 173 % 251) % 4 if mode == 3 else mode
            zeros = i % 8 if variant == 0 else 8 + i * 17 % 177
            cycle.append(zeros + 1 if variant < 2 else 0xfedcba9876543210)
        full, tail = divmod(calls, 256)
        return (full * sum(cycle) + sum(cycle[:tail])) & MASK
    nearest = runpy.run_path(str(ORIGINAL / "ebml/check.py"))["nearest"]
    bank = []
    for i in range(256):
        word = (0x9e3779b97f4a7c15 * (i + 1)) & MASK
        variant = i % 3 if mode == 3 else mode
        if variant == 0:
            word = (word & 1023) if i else 0
        elif variant == 2:
            shift = 1 + i % 11
            base = (1 << 52) | (word & ((1 << 52) - 1))
            word = ((base << shift) + (1 << (shift - 1)) + i % 3 - 1) & MASK
        bank.append(nearest(word))
    return sum(bank[i & 255] ^ i for i in range(calls)) & MASK


def summarize(rows):
    groups = {}
    for r in rows:
        cell = (r["cc"], r["shape"], int(r["address_mod64"]))
        group = groups.setdefault(cell, {}).setdefault(int(r["trial"]), {})
        group[r["arm"]] = int(r["elapsed_ns"]) / int(r["calls"])
    result = []
    for (cc, shape, pad), trials in sorted(groups.items()):
        values = list(trials.values())
        ratio = [r["candidate"] / r["parent"] for r in values]
        quartiles = statistics.quantiles(ratio, n=4, method="inclusive")
        result.append(dict(cc=cc, shape=shape, pad=pad,
                           **{a: statistics.median(r[a] for r in values) for a in ARMS},
                           ratio=statistics.median(ratio), q25=quartiles[0], q75=quartiles[2]))
    return result


def reconcile(suite):
    timed = original("timings", suite)
    for r in timed:
        mode = MODES[suite].index(r["shape"])
        if int(r["digest"]) != expected(suite, mode, int(r["calls"])):
            raise ValueError((suite, r))
    for r in original("warm", suite):
        if int(r["digest"]) != expected(suite, int(r["mode"]), int(r["calls"])):
            raise ValueError((suite, r))
    result = summarize(timed)
    with (ORIGINAL / TABLE[suite]).open() as source:
        published = list(csv.DictReader(source, delimiter="\t"))
    for row, old in zip(result, published, strict=True):
        if (row["cc"], row["shape"], row["pad"]) != (old["cc"], old["shape"], int(old["pad"])):
            raise ValueError((row, old))
        for key in (*ARMS, "ratio", "q25", "q75"):
            if row[key] != float(old[key]):
                raise ValueError((suite, key, row, old))
    return result
