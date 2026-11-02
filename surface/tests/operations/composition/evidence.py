"""Check the frozen branch-custody source neighbors, independently of lowering."""
import json
from pathlib import Path
import re
from surface.tests.retained_evidence.core_source import admitted

HERE = Path(__file__).resolve().parent

if not __debug__:
    raise RuntimeError('evidence validation requires Python assertions; do not use -O or PYTHONOPTIMIZE')


def validate_source(record, *, compact=False):
    assert record['status'] == 'passed' and not record['working_changes']
    assert re.fullmatch(r'[0-9a-f]{40}', record['source_revision'])
    assert record['core_tools_built_from'] == record['source_revision']
    assert record['source_only'] is True
    assert all(record[key] is False for key in
               ('surface_lowering', 'reference_execution', 'native_execution'))
    corpus = json.loads((HERE/('compact-rejections.json' if compact else 'rejections.json')).read_text())
    assert record['provider'] == corpus['provider']
    assert [row['id'] for row in record['checks']] == [case['id'] for case in corpus['cases']]
    for row, case in zip(record['checks'], corpus['cases']):
        assert row['control'] == case['control']
        source = (HERE/case['control']).read_text()
        for edit in case['edits']:
            assert source.count(edit['old']) == 1
            source = source.replace(edit['old'], edit['new'], 1)
        lines = source.splitlines()
        assert lines.count(case['at']) == 1
        for mode in ('positive', 'negative'):
            receipt = row[mode]
            path = '$RUNS/'+case['id']+'-'+mode+'.vive'
            assert receipt['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path]
            if mode == 'positive':
                assert receipt['exit_code'] == 0 and not receipt['stderr']
                assert admitted( receipt['stdout'])
            else:
                assert receipt['exit_code'] == 1 and not receipt['stdout']
                assert case['diagnostic'] in receipt['stderr']
                assert path+':'+str(lines.index(case['at'])+1)+':' in receipt['stderr']


def validate_words(record, *, ordering=False):
    from surface.tests.operations.retire.evidence import commands, passed
    assert record['status'] == 'passed' and record['kind'] == (
        'internal branch-plan positional result order' if ordering else 'internal branch-plan raw Core words')
    assert not record['source']['changes'] and record['source_after'] == record['source']
    assert re.fullmatch(r'[0-9a-f]{40}', record['source']['revision'])
    assert record['core_tools_built_from'] == record['source']['revision']
    assert (record['reference_observations'], record['native_observations']) == ((3, 18) if ordering else (4, 24))
    receipts = commands(record, 'label'); expected = {'provider-query', 'clang-version'}
    for receipt in receipts.values(): passed(receipt)
    query = receipts['provider-query']
    assert 'core-api' in query['argv'] and '--within' not in query['argv']
    procedures = {p['name']: p for p in json.loads(query['stdout'])['procedures']}
    assert not {'fixture_ready', 'decode_target'} & procedures.keys()
    roles = json.loads((HERE.parent/'source/roles.json').read_text())['procedures']['target_first']
    assert {edge: [f['name'] for f in procedures['target_first']['formals'] if f[edge]]
            for edge in roles} == roles
    allocation = json.loads((HERE.parent/'split/cases.json').read_text())
    observations = {}
    for case in json.loads((HERE/('ordering.json' if ordering else 'words.json')).read_text())['cases']:
        name = case['id']; path = '$RUNS/'+name+'/protocol.vive'
        expected.update(name+suffix for suffix in ('-check', '-reference', '-export'))
        assert receipts[name+'-check']['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path]
        observations[name+'-reference'] = dict(inputs=case['inputs'], ok=True, fault=None, words=case['words'])
        assert json.loads(receipts[name+'-reference']['stdout']) == observations[name+'-reference']
        for profile, flag in (('O0', '-O0'), ('O2', '-O2'), ('sanitized', '-O1')):
            stem = name+'-'+profile; expected.add(stem+'-cc')
            argv = receipts[stem+'-cc']['argv']
            assert flag in argv and argv[-2:] == ['-o', '$RUNS/'+name+'/'+profile+'.bin']
            if profile == 'sanitized':
                assert {'-fsanitize=address,undefined', '-fno-sanitize-recover=all'} <= set(argv)
            for denied in (0, 1):
                key = stem+'-'+str(denied); expected.add(key)
                assert receipts[key]['argv'] == ['$RUNS/'+name+'/'+profile+'.bin',
                                                *map(str, case['inputs']), str(denied)]
                observations[key] = allocation['allocation_denied'] if denied else dict(
                    ok=True, words=case['words'], **allocation['allocation_allowed'])
                assert json.loads(receipts[key]['stdout']) == observations[key]
    assert set(receipts) == expected and record['observations'] == observations
    if ordering:
        before = record['regression_before']
        assert not before['source']['changes']
        assert re.fullmatch(r'[0-9a-f]{40}', before['source']['revision'])
        assert re.fullmatch(r'[0-9a-f]{40}', before['core_tools_built_from'])
        assert before['source']['revision'] != record['source']['revision']
        for receipt in before['commands']: passed(receipt)
        assert [c['label'] for c in before['commands']] == ['reversed-words-check', 'reversed-words-reference']
        observed = json.loads(before['commands'][1]['stdout'])
        assert observed == dict(inputs=[7, 1], ok=True, fault=None, words=[1, 2010, 1, 1, 8])
