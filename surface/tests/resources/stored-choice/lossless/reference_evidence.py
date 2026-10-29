"""Check scripted Reference receipts against the independently frozen histories."""
from collections import defaultdict
import json
import re

from .reference_check import (HERE, SCOPE, decode_reference, environment,
                              expected_reference, input_row)


def validate(data):
    cases = json.loads((HERE / 'cases.json').read_text())['cases']
    assert data['status'] == 'passed' and data['working_changes'] == []
    assert data['source_revision'] == data['core_tools_built_from']
    assert re.fullmatch('[0-9a-f]{40}', data['source_revision'])
    assert data['limits'] == SCOPE
    assert data['reference_execution'] and not data['native_execution']
    assert not data['new_syntax_admission'] and data['foreign_leaves'] is False
    assert data['cases'] == len(cases) == 31 and data['reference_observations'] == 93
    grouped = defaultdict(list)
    for case in cases:
        grouped['-'.join(map(str, environment(case)))].append(case)
    assert len(grouped) == 10 and set(data['environments']) == set(grouped)
    for key in grouped:
        assert data['environments'][key] == dict(zip(
            ('refused_open', 'first_owner_refuses', 'second_owner_refuses', 'provider_behavior'),
            map(int, key.split('-'))))
    receipts = {c['label']: c for c in data['commands']}
    assert len(receipts) == len(data['commands']) == 81
    assert all(c['exit_code'] == 0 and not c['stderr'] and c.get('outcome') != 'timeout'
               for c in receipts.values())
    assert receipts['lean-version']['argv'] == ['$LAKE', 'env', 'lean', '--version']
    assert receipts['lean-version']['cwd'] == '$VIVE_ROOT/core'
    seen = set()
    for row in data['runs']:
        key, strategy = row['environment'], row['strategy']
        assert key in grouped and strategy in ('inline', 'shared', 'core')
        assert (key, strategy) not in seen
        seen.add((key, strategy))
        assert row['cases'] == [case['id'] for case in grouped[key]]
        label = key + '-' + strategy
        assert row['receipt'] == label + '-reference'
        reference = receipts[row['receipt']]
        source = '$RUNS/' + key + '/' + ('control' if strategy == 'core' else strategy) + '.vive'
        entry = 'observe' if strategy == 'core' else 'surface_export'
        assert reference['argv'] == ['$LAKE', 'env', 'lean', '--run',
            '$VIVE_ROOT/surface/tests/resources/stored-choice/lossless/Trace.lean', source, entry]
        assert reference['cwd'] == '$VIVE_ROOT/core'
        assert reference['stdin'] == ''.join(input_row(case) + '\n' for case in grouped[key])
        observed = [decode_reference(line) for line in reference['stdout'].splitlines()]
        assert observed == [expected_reference(case) for case in grouped[key]]
        assert receipts[label + '-check']['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source]
        if strategy != 'core':
            emit = receipts[label + '-emit']['argv']
            assert emit[:3] == ['$VIVE_ROOT/surface/vive', 'emit-core-export',
                               '$VIVE_ROOT/surface/tests/resources/stored-choice/lossless/client.vive']
            assert emit[emit.index('--calls') + 1] == strategy
            assert emit[emit.index('--core-library') + 1] == '$RUNS/' + key + '/provider.vive'
            assert emit[emit.index('--output') + 1] == source
            assert emit[emit.index('--core-query') + 1] == 'compiled'
    assert len(seen) == 30


def validate_native_common(reference, native):
    """Compare only the observations shared by the two different providers."""
    validate(reference)
    from .evidence import validate as validate_native
    from .check import decode
    validate_native(native)
    cases = json.loads((HERE / 'cases.json').read_text())['cases']
    native_receipts = {c['label']: c for c in native['commands']}
    ref_receipts = {c['label']: c for c in reference['commands']}
    ref_values = {}
    for row in reference['runs']:
        for case, value in zip(row['cases'], ref_receipts[row['receipt']]['stdout'].splitlines(), strict=True):
            ref_values[row['strategy'], case] = decode_reference(value)
    for row in native['runs']:
        actual = [decode(line) for line in native_receipts[row['receipt']]['stdout'].splitlines()]
        for case, value in zip(cases, actual, strict=True):
            shared = dict(kind=value['kind'], payload=value['payload'],
                          allocation_attempts=value['allocation_and_io'][0], held_bytes=0,
                          events=value['events'])
            assert shared == ref_values[row['strategy'], case['id']]
