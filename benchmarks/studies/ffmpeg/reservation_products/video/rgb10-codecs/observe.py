"""Run the registered client, compare its three complete outputs and observe CPU siblings."""
from pathlib import Path
import random
import statistics
import subprocess
import time


def ticks(cpu):
    if cpu is None:
        return None
    prefix = f"cpu{cpu} "
    line = next(line for line in Path("/proc/stat").read_text().splitlines() if line.startswith(prefix))
    fields = list(map(int, line.split()[1:9]))
    return [sum(fields), fields[3] + fields[4]]


def observed(program, mode, kind, film, loops, cpu, prefix=()):
    enc = int(mode == "encode")
    codec = ("r210", "r10k", "avrp")[kind]
    source, expected = (film["planes"], film[codec]) if enc else (film[codec], film["planes"])
    affinity = ["taskset", "-c", str(cpu)] if cpu is not None else []
    command = [*affinity, *prefix, program, str(enc), str(kind), source, str(loops)]
    started = time.monotonic_ns()
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    process_ns = time.monotonic_ns() - started
    if result.returncode or result.stdout != expected.read_bytes():
        raise RuntimeError((list(map(str, command)), result.returncode, len(result.stdout), result.stderr[-600:]))
    row = {"output_bytes": len(result.stdout), "process_ns": process_ns}
    if not prefix and loops > 1:
        marker, frames, thread, wall = result.stderr.decode().split()[-4:]
        if marker != "resident" or int(frames) != 3 * (loops - 1):
            raise RuntimeError(result.stderr.decode())
        row.update(frames=int(frames), thread_ns=int(thread), wall_ns=int(wall))
    return row


def clock(programs, cells, film, loops, blocks, seed, cpu, sibling):
    rows, groups = [], []
    rng = random.Random(seed)
    for cell in cells:
        origin, mode, kind = cell
        arms = list(programs[origin])
        rng.shuffle(arms)
        accepted, attempt = 0, 0
        while accepted < blocks:
            shift = accepted % len(arms)
            order = arms[shift:] + arms[:shift]
            if accepted // len(arms) % 2: order = order[::-1]
            before = ticks(sibling)
            group = []
            for arm in order:
                observation = observed(programs[origin][arm], mode, kind, film, loops, cpu)
                group.append(dict(origin=origin, mode=mode, kind=kind, arm=arm,
                                  block=accepted, attempt=attempt, **observation))
            after = ticks(sibling)
            elapsed, busy = 0, 0
            if before:
                elapsed = after[0] - before[0]
                busy = elapsed - (after[1] - before[1])
            admit = busy <= max(1, elapsed * .10)
            groups.append(dict(origin=origin, mode=mode, kind=kind, attempt=attempt,
                               block=accepted, before=before, after=after, busy_ticks=busy,
                               accepted=admit, order=order))
            for row in group: row["accepted"] = admit
            rows.extend(group)
            accepted += int(admit)
            attempt += 1
            if attempt > 8 * max(1, blocks):
                raise RuntimeError(f"Physical sibling {sibling} stayed busy for {origin} {mode} {kind}")
    return {"seed": seed, "loops": loops, "blocks": blocks, "rows": rows, "groups": groups}


def profile(program, directory, mode, kind, film, cpu):
    directory.mkdir(parents=True, exist_ok=True)
    report = directory / "calls"
    prefix = ["valgrind", "--tool=callgrind", "--collect-atstart=no", "--cache-sim=no",
              "--branch-sim=no", "--trace-children=no", "--callgrind-out-file=" + str(report),
              "--log-file=" + str(directory / "profile.log")]
    result = observed(program, mode, kind, film, 1, cpu, prefix)
    result["Ir"] = int(next(s.split()[1] for s in report.read_text().splitlines() if s.startswith("summary: ")))
    if result["Ir"] <= 0:
        raise RuntimeError(f"No registered send/receive instructions in {report}")
    return result


def ratios(series, reference="stock"):
    rows = [r for r in series["rows"] if r["accepted"]]
    baseline = {(r["origin"], r["mode"], r["kind"], r["block"]): r for r in rows if r["arm"] == reference}
    groups = {}
    for r in rows:
        base = baseline[r["origin"], r["mode"], r["kind"], r["block"]]
        groups.setdefault((r["origin"], r["mode"], r["kind"], r["arm"]), []).append(
            (r["thread_ns"] / base["thread_ns"], r["wall_ns"] / base["wall_ns"], r["thread_ns"] / r["frames"]))
    return [{"origin": k[0], "mode": k[1], "kind": k[2], "arm": k[3],
             "median_paired_cpu": statistics.median(x[0] for x in v),
             "median_paired_wall": statistics.median(x[1] for x in v),
             "median_cpu_ns_per_frame": statistics.median(x[2] for x in v)} for k, v in groups.items()]
