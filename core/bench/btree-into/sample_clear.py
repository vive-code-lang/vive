"""Run complete, paired clear lifecycles on one Linux CPU and sample its SMT sibling."""
from collections import deque
import json
import math
import os
from pathlib import Path
import random
import resource
import subprocess
import time

ARMS = ('vive-clear', 'vive-reuse', 'vive-fresh', 'rust-clear')
LAYOUTS = ('clock-first', 'kernel-first')
SEED = 1137843


def sibling_busy(cpu):
    row = next(line for line in Path('/proc/stat').read_text().splitlines() if line.startswith(f'cpu{cpu} '))
    ticks = list(map(int, row.split()[1:]))
    return sum(ticks[i] for i in (0, 1, 2, 5, 6, 7))


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def measure(out, cpu, cases, digest, target_ms):
    topology = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list').read_text().strip()
    online = set()
    for part in topology.split(','):
        bounds = list(map(int, part.split('-')))
        online.update(range(bounds[0], bounds[-1] + 1))
    sibling, = online - {cpu}
    os.sched_setaffinity(0, {cpu})
    orders = [tuple(ARMS[(i+s) % 4] for i in (0, 1, 3, 2)) for _ in range(2) for s in range(4)]
    schedule = [(case, block, order) for case in cases for block, order in enumerate(orders)]
    random.Random(SEED).shuffle(schedule)
    (out/'clear-protocol.json').write_text(json.dumps(dict(cpu=cpu, sibling=sibling, cases=cases,
        seed=SEED, orders=orders, target_ms=target_ms), indent=2)+'\n')

    with (out/'clear-samples.jsonl').open('x') as log, (out/'clear-groups.jsonl').open('x') as groups:
        def run(case, arm, repeats, phase, block=None):
            kind, n, mode, layout = case
            actual = mode + {'vive-fresh': 8, 'vive-reuse': 16}.get(arm, 0)
            exe = out/f'{kind}-{arm.split("-")[0]}-{layout}'
            argv = [str(exe), str(n), str(actual), str(repeats)]
            ticks, before = sibling_busy(sibling), child_cpu()
            start = time.monotonic_ns()
            proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            affinity = sorted(os.sched_getaffinity(proc.pid))
            stdout, stderr = proc.communicate()
            wall = time.monotonic_ns() - start
            utilization = (child_cpu() - before) * 1e9 / wall
            delta = sibling_busy(sibling) - ticks
            assert proc.returncode == 0 and not stderr and affinity == [cpu], (argv, stderr, affinity)
            value, elapsed = map(int, stdout.split())
            assert value == (digest(kind, n, mode) * repeats) % 2**64, (argv, value)
            row = dict(case=case, arm=arm, phase=phase, block=block, repeats=repeats, pid=proc.pid,
                       argv=argv, status=proc.returncode, affinity=affinity, stdout=stdout, stderr=stderr,
                       wall_ns=wall, cpu_wall=utilization, sibling_ticks=delta, elapsed_ns=elapsed)
            print(json.dumps(row), file=log, flush=True)
            return row

        counts = {}
        for case in cases:
            first = min(run(case, arm, 1, 'pilot')['elapsed_ns'] for arm in ARMS)
            count = max(1, math.ceil(45_000_000 / first))
            second = min(run(case, arm, count, 'pilot')['elapsed_ns'] for arm in ARMS)
            counts[case] = max(1, math.ceil(target_ms * 1_000_000 * count / second))

        queue = deque(schedule)
        while queue:
            case, block, order = queue.popleft()
            busy = sibling_busy(sibling)
            while True:
                time.sleep(0.075)
                sample = sibling_busy(sibling)
                if sample == busy:
                    break
                busy = sample
            rows = [run(case, arm, counts[case], 'full', block) for arm in order]
            accepted = all(r['sibling_ticks'] == 0 and r['cpu_wall'] >= 0.98 for r in rows)
            print(json.dumps(dict(case=case, block=block, order=order, accepted=accepted,
                                  pids=[r['pid'] for r in rows])), file=groups, flush=True)
            if not accepted:
                queue.append((case, block, order))
