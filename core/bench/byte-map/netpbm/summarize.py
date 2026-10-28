"""Recompute admissions and paired per-frame times, and join every child to its measurement."""

from collections import Counter, defaultdict
import argparse
import gzip
from itertools import permutations
import json
from pathlib import Path
from statistics import median, quantiles


def rows(directory, name):
    path = directory / (name + '.jsonl')
    if path.exists():
        with path.open() as source:
            yield from map(json.loads, source)
    else:
        with gzip.open(path.with_suffix('.jsonl.gz'), 'rt') as source:
            yield from map(json.loads, source)


def distribution(samples):
    q1, _, q3 = quantiles(samples, method='inclusive')
    return dict(median=median(samples), q1=q1, q3=q3)


def summarize(directory, setup):
    cpu, sibling = setup['cpu'], f'cpu{setup["sibling"]}'
    arms = ('stock', 'baseline', 'candidate')
    children = {}
    trials = defaultdict(dict)
    attempts = Counter()
    frames = Counter()

    def record(group, arm, observation):
        for child in observation['children']:
            assert child['pid'] not in children and child['affinity'] == [cpu]
            assert child['exit'] == 0 and child['start_ns'] < child['end_ns']
            assert child['cpu'] >= 0 and child['wall'] > 0
            children[child['pid']] = (group['case'], group['mode'], group['group'],
                                      group.get('attempt', 0), arm, child)

    for warm in rows(directory, 'warm'):
        record(warm, warm['arm'], warm['observation'])
    warm_count = len(children)
    for group in rows(directory, 'groups'):
        measured = group['arms']
        assert list(measured) == group['order'] and set(measured) == set(arms)
        assert len({a['frames'] for a in measured.values()}) == 1
        clean, ticks, busy, conflicts = True, 0, 0, []
        for arm, sample in measured.items():
            record(group, arm, sample)
            health = sample['health']
            first, last = (health[k][sibling] for k in ('first', 'last'))
            elapsed = sum(last) - sum(first)
            used = elapsed - (sum(last[3:5]) - sum(first[3:5]))
            assert (elapsed, used) == (health['sibling_ticks'], health['sibling_busy'])
            clean &= elapsed >= 3 and used <= .1 * elapsed
            ticks += elapsed
            busy += used
            conflicts.extend(health['narrow'])
            if group['mode'] == 'cli':
                for metric in ('cpu', 'wall'):
                    assert sample[metric] == sum(c[metric] for c in sample['children'])
            else:
                assert len(sample['children']) == 1 and sample['stride'] > 0
        accepted = clean and busy <= .05 * ticks and not conflicts
        assert (ticks, busy, conflicts, accepted) == (group['sibling_ticks'], group['sibling_busy'],
                                                       group['narrow'], group['accepted'])
        key = group['case'] + '/' + group['mode']
        attempts[key] += 1
        if accepted:
            assert group['group'] not in trials[key]
            trials[key][group['group']] = group
            frames[group['mode']] += sum(m['frames'] for m in measured.values())

    count = len(children) - warm_count
    for entry in rows(directory, 'children'):
        child = entry['proc']
        assert children.pop(child['pid']) == (entry['case'], entry['mode'], entry['group'],
                                              entry.get('attempt', 0), entry['arm'], child)
    assert not children and set(trials) == set(setup['repetitions'])
    reports = {}
    for key, by_index in trials.items():
        assert sorted(by_index) == list(range(setup['groups']))
        groups = list(by_index.values())
        orders = Counter(tuple(g['order']) for g in groups)
        assert orders == {order: setup['orders_per_permutation'] for order in permutations(arms)}
        reports[key] = {}
        for metric in ('cpu', 'wall'):
            samples = [g['arms'] for g in groups]
            data = {a: distribution([v[a][metric] / v[a]['frames'] for v in samples]) for a in arms}
            for label, arm, other in [('paired_ratio', 'baseline', 'stock'),
                                      ('candidate_over_stock', 'candidate', 'stock'),
                                      ('candidate_over_baseline', 'candidate', 'baseline')]:
                data[label] = distribution([v[arm][metric] / v[other][metric] for v in samples])
            reports[key][metric] = data
    return dict(admitted=sum(map(len, trials.values())), attempted=sum(attempts.values()),
                children=count, frames_across_accepted_arms=dict(frames),
                attempts_per_cell=dict(attempts), cells=reports)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    config = json.loads((args.directory / 'setup.json').read_text())
    print(json.dumps(summarize(args.directory, config), indent=2))
