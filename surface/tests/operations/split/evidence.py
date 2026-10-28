"""Validate split-control receipts against independent literal outcomes."""
import json
from pathlib import Path
import re

from surface.tests.operations.retire.evidence import commands, passed

HERE = Path(__file__).resolve().parent


def validate(run, *, planned=False):
    assert run['status'] == 'passed' and not run['working_changes']
    assert re.fullmatch(r'[0-9a-f]{40}', run['source_revision'])
    assert run['source_revision'] == run['core_tools_built_from']
    assert run['source_kind'] == ('generated internal literal plan; no Surface source admission' if planned
                                 else 'hand-Core split-result control; Surface candidate not compiled')
    assert (run['reference_observations'], run['native_observations']) == (6, 48)
    assert (run['mutant_reference_observations'], run['mutant_native_observations']) == (18, 18)
    corpus = json.loads((HERE/'cases.json').read_text())
    assert run['admitted_policy_mutants'] == list(corpus['mutants'])
    receipts = commands(run, 'label')
    expected_receipts = {'clang-version', 'gcc-version'}
    for name in expected_receipts: passed(receipts[name])
    if planned:
        expected_receipts.add('provider-query')
        query = receipts['provider-query']; passed(query)
        assert 'core-api' in query['argv'] and '--within' not in query['argv']
        interface = json.loads(query['stdout'])
        procedures = {proc['name']: proc for proc in interface['procedures']}
        assert 'fixture_ready' not in procedures and 'decode_target' not in procedures
        roles = json.loads((HERE.parent/'source/roles.json').read_text())['procedures']['target_first']
        assert {edge: [f['name'] for f in procedures['target_first']['formals'] if f[edge]]
                for edge in roles} == roles
    groups = set()
    for label in ('baseline', *corpus['mutants']):
        wanted_disagreements = [] if label == 'baseline' else corpus['mutants'][label]
        for suffix in ('-check', '-reference', '-export'):
            name = label+suffix; expected_receipts.add(name); passed(receipts[name])
        name = label+'-reference'; groups.add(name)
        rows = run['observations'][name]
        assert len(rows) == len(corpus['cases'])
        assert [json.loads(line) for line in receipts[name]['stdout'].splitlines()] == rows
        disagreements = []
        for case, observed in zip(corpus['cases'], rows):
            assert observed['ok'] and observed['fault'] is None and observed['inputs'] == case['inputs']
            if observed['words'] != case['words']: disagreements.append(case['id'])
        assert disagreements == wanted_disagreements
        for profile in (('clang_O0', 'clang_O2', 'gcc_O2', 'sanitized') if label == 'baseline' else ('clang_O2',)):
            stem = label+'-'+profile; groups.add(stem)
            cc = stem+'-cc'; expected_receipts.add(cc); passed(receipts[cc])
            if profile == 'sanitized':
                assert {'-fsanitize=address,undefined', '-fno-sanitize-recover=all'} <= set(receipts[cc]['argv'])
            actual_rows, disagreements = [], []
            for denied in ((0, 1) if label == 'baseline' else (0,)):
                for case in corpus['cases']:
                    name = stem+'-'+case['id']+'-'+str(denied)
                    expected_receipts.add(name); passed(receipts[name])
                    observed = json.loads(receipts[name]['stdout'])
                    expected = corpus['allocation_denied'] if denied else dict(
                        ok=True, words=case['words'], **corpus['allocation_allowed'])
                    if label == 'baseline': assert observed == expected
                    else:
                        assert observed['ok'] and {k:v for k,v in observed.items() if k != 'words'} == {
                            k:v for k,v in expected.items() if k != 'words'}
                        if observed['words'] != case['words']: disagreements.append(case['id'])
                    actual_rows.append(dict(case=case['id'], denied=denied, observed=observed))
            assert run['observations'][stem] == actual_rows
            assert disagreements == wanted_disagreements
    assert set(receipts) == expected_receipts and set(run['observations']) == groups
