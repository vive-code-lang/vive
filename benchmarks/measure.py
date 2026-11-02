"""Paired native samples. Compilation, corpus construction and checking are outside the clock."""
import math
import os
import platform
import random
import statistics

from .build import command


def median_interval(values):
    """Conservative two-sided 95% sign-test interval for a population median."""
    values = sorted(values)
    n = len(values)
    cumulative, bound = 0, None
    for i in range((n + 1) // 2):
        cumulative += math.comb(n, i)
        if 40 * cumulative > 2**n:
            break
        bound = i
    return [values[bound], values[-1 - bound]] if bound is not None else None


def summarize(rows, arms, calls, units):
    per_call = {a: statistics.median(row["ns"][a] / calls for row in rows) for a in arms}
    comparisons = {}
    for arm in arms:
        if arm != "after":
            ratios = [row["ns"]["after"] / row["ns"][arm] for row in rows]
            comparisons[arm] = {"median": statistics.median(ratios), "interval95": median_interval(ratios)}
    return {"ns_per_call": per_call, "ns_per_unit": {a: t / units for a, t in per_call.items()},
            "after_over": comparisons}


def orders(arms, blocks, rng):
    """Rotate a shuffled order so each arm occupies every position in each full cycle."""
    made = 0
    while made < blocks:
        base = list(arms)
        rng.shuffle(base)
        for i in range(min(len(base), blocks - made)):
            yield base[i:] + base[:i]
            made += 1


def invoke(product, arm, case, calls, seed):
    binding = product["arms"][arm]
    output = command([product["driver"], case.shape, binding["library"], binding["symbol"], calls, seed])
    ns, checksum = map(int, output.split())
    return ns, checksum


def host(cpu):
    if cpu is not None:
        if not hasattr(os, "sched_setaffinity"):
            raise ValueError("--cpu requires Linux CPU affinity")
        os.sched_setaffinity(0, {cpu})
    if platform.system() == "Darwin":
        model = command(["sysctl", "-n", "machdep.cpu.brand_string"]).strip()
    else:
        from pathlib import Path
        info = Path("/proc/cpuinfo").read_text()
        model = next((line.partition(":")[2].strip() for line in info.splitlines()
                      if line.startswith(("model name", "Hardware"))), platform.machine())
    return {"system": platform.system(), "architecture": platform.machine(), "cpu": model,
            "affinity": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None}


def check(cases, products, seed):
    for case in cases:
        product = products[case.kernel]
        for arm in product["arms"]:
            invoke(product, arm, case, 0, seed)
        print(f"{case.name}: checked {', '.join(product['arms'])}", flush=True)


def sample(case, product, blocks, sample_ms, seed):
    arms = list(product["arms"])
    pilot = {arm: invoke(product, arm, case, case.probe_calls, seed)[0] for arm in arms}
    calls = max(1, round(case.probe_calls * sample_ms * 1_000_000 / min(pilot.values())))
    rng, rows = random.Random(seed), []
    for order in orders(arms, blocks, rng):
        block_seed = rng.getrandbits(63)
        times, witnesses = {}, {}
        for arm in order:
            times[arm], witnesses[arm] = invoke(product, arm, case, calls, block_seed)
        if len(set(witnesses.values())) != 1:
            raise ValueError(f"{case.name}, seed {block_seed}: output checksums differ: {witnesses}")
        rows.append({"seed": block_seed, "order": order, "ns": times, "checksum": witnesses["after"]})
    return {"calls_per_sample": calls, "units_per_call": case.units_per_call, "unit": case.unit,
            "samples": rows, **summarize(rows, arms, calls, case.units_per_call)}


def render(results):
    arms = list(next(iter(results["results"].values()))["ns_per_unit"])
    reference = [a for a in arms if a != "after"]
    print("case\tunit\t" + "\t".join(f"{a} ns/unit" for a in arms)
          + "\t" + "\t".join(f"after/{a} [95%]" for a in reference))
    for name, row in results["results"].items():
        def ratio(a):
            value = row["after_over"][a]
            bounds = value["interval95"]
            return f'{value["median"]:.3f}' + (f" [{bounds[0]:.3f}, {bounds[1]:.3f}]" if bounds else "")
        print("\t".join([name, row["unit"], *(f'{row["ns_per_unit"][a]:.3f}' for a in arms),
                         *(ratio(a) for a in reference)]))
