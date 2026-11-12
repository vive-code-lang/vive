#!/usr/bin/env python3
"""Inspect retained field-gate reports against manual cases; execute no targets."""
import argparse
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def review(directory, packet, *, unit_counts=(6, 4)):
    cases = json.loads((packet / 'CASES.json').read_text())
    static = {row['id']: row for row in cases['behaviors']}
    dynamic = {row['id']: row for row in cases['native_only_effect_controls']}
    totals = {'reference': 0, 'native_static_safe': 0, 'native_static_raw': 0,
              'native_dynamic_safe': 0, 'native_dynamic_raw': 0, 'builds': 0}
    require(len(unit_counts) == 2, 'baseline/candidate unit counts required')
    for phase, expected_units in zip(('baseline', 'candidate'), unit_counts):
        report = json.loads((directory / (phase + '-report.json')).read_text())
        require(report['status'] == 'passed' and report['phase'] == phase, phase + ' status')
        require(len(report['units']) == expected_units, phase + ' unit count')
        seen_units, expected_observations = set(), set()
        counts = dict.fromkeys(totals, 0)
        for unit in report['units']:
            # Nested producer stores the canonical unit id instead of split fields.
            identity = unit.get('id') or '-'.join((unit['kind'], unit['style'], unit['entry']))
            entry = unit.get('entry', identity.rsplit('-', 1)[-1])
            require(identity not in seen_units, 'duplicate unit ' + identity)
            seen_units.add(identity)
            rows = [row for row in static.values() if row['entry'] == entry]
            expected_reference = [dict(id=row['id'], ok=row['expected']['status'] == 'returned',
                words=row['expected_reference'].get('outputs', row['expected_reference'].get('words')),
                fault=None, allocations=0,
                owners_created=0, owners_released=[], elements_held=0,
                byte_regions=row['expected_reference'].get('byte_regions', [])) for row in rows]
            require(unit['reference']['actual'] == expected_reference, identity + ' Reference')
            counts['reference'] += len(rows)
            rows += [row for row in dynamic.values()
                     if row.get('entry', 'repeated') == entry]
            for mode in ('O0', 'O3'):
                for row in rows:
                    expected_observations.add((identity, mode, row['id']))
            counts['builds'] += 2
        seen = set()
        for observation in report['observations']:
            key = observation['unit'], observation['mode'], observation['id']
            require(key in expected_observations and key not in seen, 'unexpected/duplicate native observation')
            seen.add(key)
            is_dynamic = observation['id'] in dynamic
            row = (dynamic if is_dynamic else static)[observation['id']]
            ok = row['expected']['status'] == 'returned'
            value = row['expected']['value']
            trace = row.get('expected_native_callback_trace', row.get('expected_callback_trace'))
            expected = dict(safe=dict(ok=ok, value=value), raw=dict(ok=ok, word=value if ok else 0),
                            safe_trace=trace, raw_trace=trace, unchanged_projected_input=True)
            require(observation['actual'] == expected, str(key) + ' native')
            cohort = 'dynamic' if is_dynamic else 'static'
            require(observation['cohort'] == cohort, 'cohort mismatch')
            for route in ('safe', 'raw'):
                counts['native_' + cohort + '_' + route] += 1
        require(seen == expected_observations, phase + ' missing native rows')
        require(report['counts'] == counts, phase + ' counts')
        for name, value in counts.items():
            totals[name] += value
    return {'status': 'passed saved manual-row inspection', 'counts': totals,
            'limits': 'No target execution, source/tool qualification, callback theorem or agent-cost result.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--packet', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(review(args.directory, args.packet), indent=2))
