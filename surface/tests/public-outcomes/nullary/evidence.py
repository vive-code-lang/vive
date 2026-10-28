"""Validate the retained optimization against frozen independent expectations."""
import json
from pathlib import Path

from surface.tests.public_outcome_evidence import validate as validate_public

HERE = Path(__file__).resolve().parent
SOURCE = 'f6fff5c41dcc80c1c48f0bf4797a186c736d6af3'
TREE = '949ebabee759cef1b3d476228ef833845900763a'
BEFORE = 'e90a99b951bbee6adf00c0a49b50889f91ea4ede'
TOOLS = 'e0a6a02a1bd6975d5dd233d64f0fa444590d3cd9'


def validate(records):
    validate_public(records['main'], source=SOURCE, tree=TREE, tools=TOOLS, original_attempts=False)
    cases = json.loads((HERE / 'bounds.json').read_text())['cases']
    expected = [dict(inputs=c['inputs'], ok=c['expected']['status']=='returned',
                     words=c['expected']['words'], fault=None) for c in cases]
    assert set(records['bounds']) == {'clang', 'gcc'}
    for name, run in [('before', records['bounds_before']), *records['bounds'].items()]:
        assert run['status'] == 'passed' and run['source'] == (BEFORE if name=='before' else SOURCE)
        assert run['core_tools'] == TOOLS and run['freeze'] == '449fa142'
        assert run['reference_count'] == 90 and run['native_count'] == 270
        assert set(run['groups']) == {'inline', 'shared'}
        for group in run['groups'].values():
            assert group['reference'] == expected
            assert set(group['native']) == {'O0', 'O2', 'sanitized'}
            assert all(observations == expected for observations in group['native'].values())
        assert len(run['controls']) == 4
        assert {c['id'] for c in run['controls']} == {s+'-'+m for s in ('inline', 'shared')
            for m in ('missing-first-bound', 'missing-mixed-padding')}
        for control in run['controls']:
            case = next(c for c in cases if c['id'] == control['case'])
            assert case['expected']['status'] == 'trap'
            assert control['admitted'] and control['detected']
            assert control['reference'] == control['native'] == dict(inputs=case['inputs'], ok=True, words=[7], fault=None)
        assert all(c['exit_code'] == 0 for c in run['commands'])
        logs = [c for c in run['commands'] if c['label'].endswith('-sanitized')]
        assert len(logs) == 2 and all(c['stderr_bytes'] == 0 for c in logs)

    rows = json.loads((HERE / 'cases.json').read_text())['cases']
    ref = [dict(inputs=r['words'], ok=r['expected']['status']=='returned', words=r['expected']['words'], fault=None)
           for r in rows]
    native = [r['expected'] for r in rows]
    valid = next(r['expected'] for r in rows if r['id'] == 'valid-zero')
    assert set(records['physical']) == {'before', 'after'}
    for arm, run in records['physical'].items():
        assert run['status'] == 'passed' and run['source'] == (BEFORE if arm=='before' else SOURCE)
        assert run['core_tools'] == TOOLS and run['freeze'] == '8ab8d6d9'
        assert set(run['groups']) == {e+'-'+s for e in ('run', 'forwarded') for s in ('inline', 'shared')}
        commands = {c['label']: c for c in run['commands']}
        assert len(commands) == len(run['commands']) == 648
        assert all(c['exit'] == 0 for c in commands.values())
        sanitizer_labels = []
        for label, group in run['groups'].items():
            assert group['reference'] == dict(count=34, observations=ref)
            assert {Path(cc).name for cc in group['native']} == {'gcc', 'clang'}
            for cc, profiles in group['native'].items():
                assert set(profiles) == {'normal', 'san'}
                assert all(p == dict(count=34, observations=native) for p in profiles.values())
                sanitizer_labels += [label+'-'+Path(cc).name+'-san-'+r['id'] for r in rows]
            assert set(group['delayed']) == {'first', 'last'}
            for position, control in group['delayed'].items():
                row = next(r for r in rows if r['id'] == position+'-invalid-2')
                wanted = dict(inputs=row['words'], ok=False, words=[], fault=None)
                assert control['reference_agrees_with_trap'] == dict(count=1, observations=[wanted])
                wrong = row['expected'] | dict(events=valid['events'], finalizations=valid['finalizations'])
                assert wrong != row['expected'] and len(wrong['events']) == 5
                assert {Path(cc).name for cc in control['detected_by']} == {'gcc', 'clang'}
                assert all(obs == dict(count=1, observations=[wrong]) for obs in control['detected_by'].values())
        assert len(sanitizer_labels) == 272
        assert all(commands[label]['stderr_bytes'] == 0 for label in sanitizer_labels)

    comparison = records['comparison']
    assert comparison['status'] == 'passed' and comparison['core_tools'] == TOOLS
    assert comparison['revisions'] == dict(before=BEFORE, after=SOURCE)
    for strategy in ('inline', 'shared'):
        before, after = [comparison['results'][arm][strategy] for arm in ('before', 'after')]
        assert before['core_bytes'] - after['core_bytes'] == 185
        assert (before['c_bytes'], after['c_bytes']) == (1610, 1331)
        assert before['equality_tests'] - after['equality_tests'] == 4
        assert before['labels'] - after['labels'] == 9
        assert before['machine_text'] == after['machine_text']
        assert all(value['equal_to_before'] for value in after['machine_text'].values())
