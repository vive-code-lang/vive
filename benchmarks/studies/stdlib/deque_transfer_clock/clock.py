"""Grade the physical pilots and balanced groups from the original collection clock."""
from collections import Counter
import json
from pathlib import Path

MASK = (1 << 64) - 1


def json_lines(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def grade(directory, name, digest):
    samples = json_lines(directory / f'{name}-samples.jsonl')
    groups = json_lines(directory / f'{name}-groups.jsonl')
    plan = json.loads((directory / f'{name}-protocol.json').read_text())
    return grade_rows(samples, groups, plan, digest)


def grade_rows(samples, groups, plan, digest, *, require_complete=True):
    cases = {tuple(x) for x in plan['cases']}
    by_pid = {r['pid']: r for r in samples}
    if len(by_pid) != len(samples):
        raise ValueError('duplicate child PID in ring clock')
    pilots = Counter()
    for row in samples:
        case = tuple(row['case'])
        kind, n, mode, layout = case
        value, elapsed = map(int, row['stdout'].split())
        expected = digest(kind, n, mode) * row['repeats'] & MASK
        argv = [f'{kind}-{row["arm"]}-{layout}', str(n), str(mode), str(row['repeats'])]
        if (case not in cases or row['status'] or expected != value or elapsed != row['elapsed_ns']
                or [Path(row['argv'][0]).name, *row['argv'][1:]] != argv):
            raise ValueError(f'child {row["pid"]} disagrees with its source input or result')
        if row['phase'] == 'pilot':
            pilots[case, row['arm']] += 1
    if any(pilots[case, arm] != 2 for case in cases for arm in plan['modes']):
        raise ValueError('calibration requires two pilots per case and role')
    seen = set()
    admitted = Counter()
    for group in groups:
        case = tuple(group['case'])
        children = [by_pid[pid] for pid in group['pids']]
        block = group['block']
        actual = all(r['sibling_ticks'] == 0 and r['cpu_wall'] >= 0.98 for r in children)
        if (group['order'] != plan['orders'][block] or [r['arm'] for r in children] != group['order']
                or actual != group['accepted'] or any(tuple(r['case']) != case or r['block'] != block
                or r['phase'] != 'full' or r['pid'] in seen for r in children)):
            raise ValueError(f'{case} block {block} differs from its physical children')
        seen.update(group['pids'])
        if actual:
            admitted[case, block] += 1
    if seen != {r['pid'] for r in samples if r['phase'] == 'full'}:
        raise ValueError('full child tape and group PID set differ')
    if any(count > 1 for count in admitted.values()):
        raise ValueError('repeated admission for the same balanced group')
    if require_complete and sum(admitted.values()) != len(cases) * len(plan['orders']):
        raise ValueError('incomplete balanced pair schedule')
    return {'cells': len(cases), 'pilots': sum(pilots.values()), 'physical_children': len(samples),
            'attempted_groups': len(groups), 'admitted_groups': sum(admitted.values()),
            'rejected_groups': len(groups) - sum(admitted.values()), 'target_ms': plan['target_ms']}
