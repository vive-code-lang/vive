#!/usr/bin/env python3
"""Inspect saved captured-root original-36 ordering observations; run no compiler or target."""
import argparse
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def review(directory, packet):
    packet = json.loads((packet / 'CASES.json').read_text())
    cases = packet['cases']; ids = [row['id'] for row in cases]
    require(len(ids) == len(set(ids)) == 36, 'manual cohort must contain 36 unique rows')
    reuse = packet['reuse']; totals = {'reference': 0, 'native': 0, 'builds': 0}
    phases = {'baseline': ['CoreA-authored', 'direct_fields-inline', 'direct_fields-shared'],
              'candidate': ['candidate-inline', 'candidate-shared']}
    frozen_behavior = None
    for phase, units in phases.items():
        report = json.loads((directory / (phase + '-report.json')).read_text())
        same((report['phase'], report['status']), (phase, 'passed'), 'incomplete runtime phase')
        same(report['freeze'], '7ddff90dce7ca93d3e6f3b6140e2b4efef5ffd25', 'input freeze differs')
        same(report['head_start'], report['head_end'], 'qualification HEAD changed')
        argv = ['git', 'show', reuse['revision'] + ':' + reuse['path']]
        copies = [c for c in report['commands'] if c['argv'] == argv]
        require(len(copies) == 1, 'missing/duplicate frozen behavior input copy')
        same((copies[0]['returncode'], copies[0]['stderr']), (0, ''), 'failed input capture')
        behavior = json.loads(copies[0]['stdout'])['cases']
        if frozen_behavior is None: frozen_behavior = behavior
        same(behavior, frozen_behavior, 'phase input copies differ')
        same([row['id'] for row in behavior], ids, 'changed frozen input order')
        wanted, regions = {}, {}
        for manual, literal in zip(cases, behavior):
            original = manual['expected_original']; code = original['code']
            require(type(code) is int and code in (0, 1, 2), 'invalid manual code')
            same(literal['expected'], original, 'manual decision differs from frozen source')
            same(original['ok'], True, 'ordinary refusal outside original cohort')
            same(manual['expected_source'], {'variant': 'Ok', 'code': code}, 'Reply mapping changed')
            public = {'ok': True, 'words': [1, code]}
            same(manual['expected_public'], public, 'public carrier mapping changed')
            wanted[manual['id']] = public
            strings = [s for c in literal['order']['conditions'] for s in c['fields']]
            strings += [f['name'] for f in literal['index']['fields']]
            regions[manual['id']] = [list(s.encode('utf-8')) for s in strings]
        same([unit['id'] for unit in report['units']], units, 'unit coverage changed')
        for unit in report['units']:
            observations = unit['reference']['actual']
            same([row['id'] for row in observations], ids, 'Reference coverage changed')
            for actual in observations:
                identity = actual['id']
                same(actual, {'id': identity, **wanted[identity], 'fault': None,
                     'allocations': 0, 'owners_created': 0, 'owners_released': [],
                     'elements_held': 0, 'byte_regions': regions[identity]}, 'Reference state differs: ' + identity)
            totals['reference'] += len(observations)
        observations = report['observations']
        keys = [(r['unit'], r['mode'], r['id']) for r in observations]
        same(sorted(keys), sorted((u, m, i) for u in units for m in ('O0', 'O3') for i in ids),
             'native unit/mode/row coverage changed')
        for row in observations:
            same(row['actual'], {**wanted[row['id']], 'allocations':
                 {'alloc': 0, 'alloc_zeroed': 0, 'realloc': 0, 'dealloc': 0},
                 'unchanged_input': True}, 'native state differs: ' + str((row['unit'], row['mode'], row['id'])))
        counts = {'reference': 36 * len(units), 'native': 72 * len(units), 'builds': 2 * len(units)}
        same(report['counts'], counts, 'reported totals differ from complete cohort')
        for key in totals:
            if key != 'reference': totals[key] += counts[key]
    return {'status': 'passed saved manual captured ordering review', **totals,
            'limits': 'Retained actuals/manual inputs only; no replay, callback parity or fresh execution.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--packet', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(review(args.directory, args.packet), indent=2))
