#!/usr/bin/env python3
"""Check saved indexed-capture observations against frozen manual rows; execute no targets."""
import argparse
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def review(directory, packet=Path(__file__).resolve().parent):
    cases = json.loads((packet / 'CASES.json').read_text())
    static = {row['id']: row for row in cases['behaviors']}
    dynamic = {row['id']: row for row in cases['native_only_effect_controls']}
    entries = ('run', 'pair', 'called')
    require(len(static) == len(cases['behaviors']) == 16, 'exact sixteen static manual rows')
    require(len(dynamic) == len(cases['native_only_effect_controls']) == 2, 'exact two native effect rows')
    totals = dict.fromkeys(('reference', 'native_static_safe', 'native_static_raw',
                           'native_dynamic_safe', 'native_dynamic_raw', 'builds'), 0)
    for phase, prefixes in (('baseline', ('direct-core-authored', 'accessor-inline', 'accessor-shared')),
                            ('candidate', ('candidate-inline', 'candidate-shared'))):
        report = json.loads((directory / (phase + '-report.json')).read_text())
        require(report['status'] == 'passed' and report['phase'] == phase, phase + ' status')
        units = {unit['id']: unit for unit in report['units']}
        expected_units = {prefix + '-' + entry for prefix in prefixes for entry in entries}
        require(len(units) == len(report['units']) and set(units) == expected_units,
                phase + ' exact unit coverage')
        expected_native = {}
        counts = dict.fromkeys(totals, 0)
        for identity, unit in units.items():
            entry = identity.rsplit('-', 1)[-1]
            accessor = identity.startswith('accessor-')
            rows = [row for row in static.values() if row['entry'] == entry]
            expected_reference = [dict(id=row['id'], ok=row['expected']['status'] == 'returned',
                words=row['expected_reference']['words'], fault=None, allocations=0,
                owners_created=0, owners_released=[], elements_held=0,
                byte_regions=row['expected_reference']['byte_regions']) for row in rows]
            require(unit['reference']['actual'] == expected_reference, identity + ' Reference')
            counts['reference'] += len(rows)
            if not accessor:
                rows += [row for row in dynamic.values() if row['entry'] == entry]
            for mode in ('O0', 'O3'):
                for row in rows:
                    expected_native[identity, mode, row['id']] = (row, accessor)
            counts['builds'] += 2
        seen = set()
        for observation in report['observations']:
            key = observation['unit'], observation['mode'], observation['id']
            require(key in expected_native and key not in seen, 'unexpected/duplicate native observation')
            seen.add(key)
            row, accessor = expected_native[key]
            actual = observation['actual']
            ok, value = row['expected']['status'] == 'returned', row['expected']['value']
            require(actual['safe'] == dict(ok=ok, value=value), str(key) + ' safe')
            require(actual['raw'] == dict(ok=ok, word=value if ok else 0), str(key) + ' raw')
            require(actual['unchanged_projected_input'] is True, str(key) + ' input preservation')
            require(set(actual) == {'safe', 'raw', 'safe_trace', 'raw_trace', 'unchanged_projected_input'},
                    str(key) + ' observer shape')
            require(observation['trace_checked'] is (not accessor), str(key) + ' trace scope')
            if not accessor:
                require(actual['safe_trace'] == row['expected_capture_trace'] and
                        actual['raw_trace'] == row['expected_capture_trace'], str(key) + ' capture trace')
            else:
                require(isinstance(actual['safe_trace'], list) and isinstance(actual['raw_trace'], list),
                        str(key) + ' retained accessor schedules')
            cohort = 'dynamic' if row['id'] in dynamic else 'static'
            require(observation['cohort'] == cohort, str(key) + ' cohort')
            for route in ('safe', 'raw'):
                counts['native_' + cohort + '_' + route] += 1
        require(seen == set(expected_native), phase + ' missing native observations')
        require(report['counts'] == counts, phase + ' counts')
        for name, value in counts.items():
            totals[name] += value
    return dict(status='passed saved indexed-capture manual-row inspection', counts=totals,
                limits='No target replay, source/tool qualification, native clear counter or cost result.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--packet', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(review(args.directory, args.packet), indent=2))
