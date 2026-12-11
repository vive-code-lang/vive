"""Paired native samples. Compilation, corpus construction and checking are outside the clock."""
from contextlib import contextmanager, ExitStack
from concurrent.futures import ThreadPoolExecutor
import math
import os
import platform
import random
import statistics
import subprocess
import tempfile
import time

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
    output = command([product["driver"], case.shape, binding["library"], binding["symbol"], calls, seed],
                     cwd=product.get("inputs"))
    ns, checksum = map(int, output.split())
    return ns, checksum


@contextmanager
def stream_driver(product, arm, case):
    binding = product["arms"][arm]
    args = [product["driver"], case.shape, binding["library"], binding["symbol"], "--stream"]
    with tempfile.TemporaryFile(mode="w+t", errors="replace") as errors:
        with subprocess.Popen(args, cwd=product.get("inputs"), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=errors, text=True, bufsize=1) as proc:
            def run(calls, seed):
                proc.stdin.write(f"{calls} {seed}\n")
                proc.stdin.flush()
                output = proc.stdout.readline()
                if not output:
                    errors.seek(0)
                    raise RuntimeError(f"{case.name} / {arm}, calls {calls}, seed {seed}\n{errors.read()}")
                return tuple(map(int, output.split()))

            yield run
        if proc.returncode:
            errors.seek(0)
            raise RuntimeError(f"{case.name} / {arm}: driver exited {proc.returncode}\n{errors.read()}".rstrip())


@contextmanager
def sample_drivers(product, case, stream):
    if not stream:
        yield lambda arm, calls, seed: invoke(product, arm, case, calls, seed)
        return
    with ExitStack() as stack:
        workers = {arm: stack.enter_context(stream_driver(product, arm, case)) for arm in product["arms"]}
        yield lambda arm, calls, seed: workers[arm](calls, seed)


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


def checked_witness(case, seed, witnesses):
    if len(set(witnesses.values())) != 1:
        raise ValueError(f"{case.name}, seed {seed}: one-call checksums differ: {witnesses}")
    return witnesses["after"]


def check_case(case, product, seed):
    with sample_drivers(product, case, product.get("stream_samples", False)) as run:
        witnesses = {}
        for arm in product["arms"]:
            run(arm, 0, seed)
            _, witnesses[arm] = run(arm, 1, seed)
        return checked_witness(case, seed, witnesses)


def check_arm(group, product, arm, seed):
    binding = product["arms"][arm]
    args = [product["driver"], "--check", binding["library"], binding["symbol"], seed,
            "--", *(case.shape for case in group)]
    try:
        proc = subprocess.run(list(map(str, args)), cwd=product.get("inputs"), text=True, errors="replace",
                              capture_output=True)
    except OSError as error:
        return [str(error)] * len(group)
    if proc.returncode:
        return [f"driver exited {proc.returncode}\n{proc.stderr}".rstrip()] * len(group)
    missing = proc.stderr.strip() or f"driver exited {proc.returncode} without a witness"
    results = [missing] * len(group)
    for line in proc.stdout.splitlines():
        index, status, value = line.split(" ", 2)
        results[int(index)] = int(value) if status == "ok" else (value + "\n" + proc.stderr).rstrip()
    return results


def check(cases, products, seed, jobs):
    groups = {}
    for case in cases:
        groups.setdefault(case.kernel, []).append(case)

    def verify(group):
        passed, failures = {}, {}
        product = products[group[0].kernel]
        checks = {}
        if product.get("batch_checks"):
            try:
                checks = {arm: check_arm(group, product, arm, seed) for arm in product["arms"]}
            except (ValueError, IndexError) as error:
                # Attribute unexpected fixture output to its shape with the single-case protocol.
                print(f"{group[0].kernel}: verifying shapes individually after invalid check output: {error}",
                      flush=True)
        for index, case in enumerate(group):
            try:
                if checks:
                    witnesses = {arm: rows[index] for arm, rows in checks.items()}
                    for arm, value in witnesses.items():
                        if isinstance(value, str):
                            raise RuntimeError(f"{case.name} / {arm}, seed {seed}: {value}")
                    passed[case.name] = checked_witness(case, seed, witnesses)
                else:
                    passed[case.name] = check_case(case, product, seed)
                print(f"{case.name}: checked {', '.join(product['arms'])}", flush=True)
            except (OSError, RuntimeError, ValueError) as error:
                failures[case.name] = str(error)
                print(f"{case.name}: {error}", flush=True)
        return passed, failures

    passed, failures = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for witnesses, errors in pool.map(verify, groups.values()):
            passed.update(witnesses)
            failures.update(errors)
    return passed, failures


def calibrate(case, arms, run, sample_ms, seed):
    probe = min(case.probe_calls, case.max_calls or case.probe_calls)
    wall_budget_ms = max(25.0, 8 * sample_ms)
    wall_budget_ns = wall_budget_ms * 1_000_000
    zero_deadline_ns = time.perf_counter_ns() + len(arms) * wall_budget_ns
    while True:
        pilot, wall = {}, {}
        for arm in arms:
            start = time.perf_counter_ns()
            pilot[arm], _ = run(arm, probe, seed)
            wall[arm] = time.perf_counter_ns() - start
        shortest = min(pilot.values())
        slowest_wall = max(wall.values())
        if shortest <= 0:
            larger = min(probe * 8, case.max_calls or probe * 8)
            out_of_time = slowest_wall >= wall_budget_ns or time.perf_counter_ns() >= zero_deadline_ns
            if shortest < 0 or larger == probe or out_of_time:
                raise ValueError(f"{case.name}: no positive interval after {probe} calls: {pilot}")
            probe = larger
            continue
        target = max(1, round(probe * sample_ms * 1_000_000 / shortest))
        if case.max_calls is not None:
            target = min(target, case.max_calls)
        # Grow in steps so fixed preflight cost amortizes without multiplying an expensive
        # per-call fixture by the ratio of setup time to a short marked interval.
        if slowest_wall >= wall_budget_ns:
            target = min(target, max(1, int(probe * wall_budget_ns / slowest_wall)))
            break
        if target <= probe:
            break
        probe = min(probe * 8, target)
    return target, {"calls": probe, "ns": pilot, "wall_ns": wall, "wall_budget_ms": wall_budget_ms}


def sample(case, product, blocks, sample_ms, seed, isolated=False):
    start = time.perf_counter_ns()
    arms = list(product["arms"])
    stream = product.get("stream_samples", False) and not isolated
    with sample_drivers(product, case, stream) as run:
        for arm in arms:
            run(arm, 0, seed)
        calls, pilot = calibrate(case, arms, run, sample_ms, seed)
        limit = case.max_calls or calls * 8
        while True:
            rng, rows = random.Random(seed), []
            for order in orders(arms, blocks, rng):
                block_seed = rng.getrandbits(63)
                times, witnesses = {}, {}
                for arm in order:
                    times[arm], witnesses[arm] = run(arm, calls, block_seed)
                if len(set(witnesses.values())) != 1:
                    raise ValueError(f"{case.name}, seed {block_seed}: output checksums differ: {witnesses}")
                shortest = min(times.values())
                if shortest <= 0:
                    larger = min(calls * 8, limit)
                    if shortest < 0 or larger == calls:
                        raise ValueError(f"{case.name}, seed {block_seed}: no positive interval after {calls} calls: {times}")
                    pilot.setdefault("zero_sample_retries", []).append({"calls": calls, "block": len(rows), "ns": times})
                    calls = larger
                    break
                rows.append({"seed": block_seed, "order": order, "ns": times, "checksum": witnesses["after"]})
            else:
                break
    return {"calls_per_sample": calls, "units_per_call": case.units_per_call, "unit": case.unit,
            "wall_ms": (time.perf_counter_ns() - start) / 1_000_000,
            "driver_lifetime": "per-arm-per-case" if stream else "per-sample",
            "pilot": pilot,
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
