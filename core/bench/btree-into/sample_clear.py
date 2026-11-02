"""Time complete collection calls on one Linux CPU and sample its SMT sibling."""
from collections import deque
from itertools import permutations
import json
import math
import os
from pathlib import Path
import random
import resource
import subprocess
import time

CLEAR_MODES = {'vive-clear': 0, 'vive-reuse': 16, 'vive-fresh': 8, 'rust-clear': 0}
LAYOUTS = ('clock-first', 'kernel-first')
SEED = 1137843


def sibling_busy(cpu):
    row = next(line for line in Path('/proc/stat').read_text().splitlines() if line.startswith(f'cpu{cpu} '))
    ticks = list(map(int, row.split()[1:]))
    return sum(ticks[i] for i in (0, 1, 2, 5, 6, 7))


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def balanced_orders(arms):
    width = len(arms)
    if width == 1:
        return [arms]
    if width == 3:
        return list(permutations(arms))
    if width >= 5:
        rotation = [0]
        for low in range(1, (width + 1) // 2):
            rotation.extend((low, width - low))
        if width % 2 == 0:
            rotation.append(width // 2)
        forward = [tuple(arms[(i + shift) % width] for i in rotation) for shift in range(width)]
        return forward + [tuple(reversed(order)) for order in forward] if width % 2 else forward
    sequence = (0, 1) if width == 2 else (0, 1, 3, 2)
    return [tuple(arms[(i + shift) % width] for i in sequence)
            for _ in range(8 // width) for shift in range(width)]


def measure(out, cpu, cases, digest, target_ms, *, modes=CLEAR_MODES, seed=SEED, name="clear",
            per_arm_time=False, orders=None, pilot_ms=45, require_quiet=True, max_attempts=None):
    arms = tuple(modes)
    topology = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list').read_text().strip()
    online = set()
    for part in topology.split(','):
        bounds = list(map(int, part.split('-')))
        online.update(range(bounds[0], bounds[-1] + 1))
    sibling, = online - {cpu}
    os.sched_setaffinity(0, {cpu})
    orders = balanced_orders(arms) if orders is None else orders
    schedule = [(case, block, order) for case in cases for block, order in enumerate(orders)]
    random.Random(seed).shuffle(schedule)
    (out/f'{name}-protocol.json').write_text(json.dumps(dict(cpu=cpu, sibling=sibling, cases=cases,
        seed=seed, modes=modes, orders=orders, target_ms=target_ms,
        **({"calibration": "equal target time per arm"} if per_arm_time else {})), indent=2)+'\n')

    with (out/f'{name}-samples.jsonl').open('x') as log, (out/f'{name}-groups.jsonl').open('x') as groups:
        def run(case, arm, repeats, phase, block=None):
            kind, n, mode, layout = case
            actual = mode + modes[arm]
            exe = out/f'{kind}-{arm.split("-")[0]}-{layout}'
            argv = [str(exe), str(n), str(actual), str(repeats)]
            ticks, before = sibling_busy(sibling), child_cpu()
            start_utc = time.time_ns()
            start = time.monotonic_ns()
            proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            affinity = sorted(os.sched_getaffinity(proc.pid))
            stdout, stderr = proc.communicate()
            wall = time.monotonic_ns() - start
            end_utc = time.time_ns()
            utilization = (child_cpu() - before) * 1e9 / wall
            delta = sibling_busy(sibling) - ticks
            assert proc.returncode == 0 and not stderr and affinity == [cpu], (argv, stderr, affinity)
            value, elapsed = map(int, stdout.split())
            assert value == (digest(kind, n, mode) * repeats) % 2**64, (argv, value)
            row = dict(case=case, arm=arm, phase=phase, block=block, repeats=repeats, pid=proc.pid,
                       argv=argv, status=proc.returncode, affinity=affinity, stdout=stdout, stderr=stderr,
                       start_utc_ns=start_utc, end_utc_ns=end_utc, wall_ns=wall,
                       cpu_wall=utilization, sibling_ticks=delta, elapsed_ns=elapsed)
            print(json.dumps(row), file=log, flush=True)
            return row

        counts = {}
        for case in cases:
            first = {arm: run(case, arm, 1, 'pilot')['elapsed_ns'] for arm in arms}
            pilot = {arm: max(1, math.ceil(pilot_ms * 1_000_000 / (ns if per_arm_time else min(first.values()))))
                     for arm, ns in first.items()}
            second = {arm: run(case, arm, pilot[arm], 'pilot')['elapsed_ns'] for arm in arms}
            counts[case] = {arm: max(1, math.ceil(target_ms * 1_000_000 * pilot[arm] /
                                (ns if per_arm_time else min(second.values()))))
                            for arm, ns in second.items()}

        queue = deque(schedule)
        attempts = 0
        while queue:
            case, block, order = queue.popleft()
            busy = sibling_busy(sibling)
            while require_quiet:
                time.sleep(0.075)
                sample = sibling_busy(sibling)
                if sample == busy:
                    break
                busy = sample
            rows = [run(case, arm, counts[case][arm], 'full', block) for arm in order]
            accepted = all(r['sibling_ticks'] == 0 and r['cpu_wall'] >= 0.98 for r in rows)
            print(json.dumps(dict(case=case, block=block, order=order, accepted=accepted,
                                  pids=[r['pid'] for r in rows])), file=groups, flush=True)
            attempts += 1
            if require_quiet and not accepted:
                queue.append((case, block, order))
                if max_attempts is not None and attempts >= max_attempts:
                    raise RuntimeError(f"CPU {cpu} did not admit all {len(schedule)} groups in {attempts} attempts")
