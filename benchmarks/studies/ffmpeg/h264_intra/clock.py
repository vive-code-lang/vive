"""The paired resident H.264 decoder experiment, using the original case and arm orders."""
import itertools
import random
import statistics
import subprocess


def schedule(cases, arms, pairs, seed=264):
    permutations = list(itertools.permutations(arms))
    if pairs < len(permutations) or pairs % len(permutations):
        raise ValueError("pairs must contain complete sets of balanced arm orders")
    rng = random.Random(seed)
    orders = {name: permutations * (pairs // len(permutations)) for name in cases}
    for batch in orders.values():
        rng.shuffle(batch)
    for block in range(pairs):
        visit = list(cases)
        rng.shuffle(visit)
        for name in visit:
            yield block, name, orders[name][block]


def timed(client, stream, repeats):
    return tuple(map(int, subprocess.check_output([client, "decode", stream, str(repeats)], text=True).split()))


def measure(clients, streams, pairs, repeats, seed=264):
    rows = []
    for block, name, order in schedule(streams, clients, pairs, seed):
        values = {arm: timed(clients[arm], streams[name], repeats) for arm in order}
        frames, sample = values["stock"][1:]
        if any(v[1:] != (frames, sample) for v in values.values()):
            raise ValueError(f"Frame count or observed sample changed in {name}, block {block}")
        rows.append({"pair": block, "stream": name, "order": list(order), "frames": frames, "sample": sample,
                     "ns": {arm: value[0] for arm, value in values.items()}})
    return rows


def summarize(rows, cases, arms, candidate="vive"):
    result = {}
    for name in cases:
        observations = [r for r in rows if r["stream"] == name]
        cell = {"fps": {arm: statistics.median(r["frames"] * 1e9 / r["ns"][arm] for r in observations)
                        for arm in arms}}
        for control in arms:
            if control == candidate:
                continue
            ratios = [r["ns"][candidate] / r["ns"][control] for r in observations]
            q1, _, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
            cell[candidate + "_over_" + control] = statistics.median(ratios)
            cell["iqr" if control == "stock" else "iqr_" + control] = [q1, q3]
        result[name] = cell
    return result
