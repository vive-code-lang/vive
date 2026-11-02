"""Validate the returned words and quiet CPU groups in the Linux collection clock."""
from collections import Counter


def grade(tape, digest):
    protocol, groups = tape['protocol'], tape['groups']
    samples = {row['pid']: row for row in tape['samples']}
    for row in samples.values():
        kind, size, mode, _ = row['case']
        value, elapsed = map(int, row['stdout'].split())
        expected = digest(kind, size, mode) * row['repeats'] % (1 << 64)
        if (value, elapsed, row['status'], row['stderr']) != (expected, row['elapsed_ns'], 0, ''):
            raise ValueError(f"Child {row['pid']} differs from its returned-word or clock witness")
        if row['affinity'] != [protocol['cpu']]:
            raise ValueError(f"Child {row['pid']} ran outside the recorded CPU placement")

    selected = Counter()
    for group in groups:
        children = [samples[pid] for pid in group['pids']]
        expected_order = protocol['orders'][group['block']]
        observed_order = [row['arm'] for row in children]
        same_group = all(row['case'] == group['case'] and row['block'] == group['block']
                         and row['phase'] == 'full' for row in children)
        if not same_group or observed_order != expected_order or observed_order != group['order']:
            raise ValueError(f"Child order differs for {group['case']} block {group['block']}")
        quiet = all(row['sibling_ticks'] == 0 and row['cpu_wall'] >= 0.98 for row in children)
        if quiet != group['accepted']:
            raise ValueError(f"Recorded admission differs for {group['case']} block {group['block']}")
        if quiet:
            selected[tuple(group['case']), group['block']] += 1
    schedule = {(tuple(case), block) for case in protocol['cases'] for block in range(len(protocol['orders']))}
    if set(selected) != schedule or any(count != 1 for count in selected.values()):
        raise ValueError('The accepted groups do not cover the recorded schedule exactly once')
    return dict(cases=len(protocol['cases']), orders=protocol['orders'], seed=protocol['seed'],
                target_ms=protocol['target_ms'], children=len(samples),
                pilots=sum(row['phase'] == 'pilot' for row in samples.values()),
                attempted_groups=len(groups), admitted_groups=len(selected))
