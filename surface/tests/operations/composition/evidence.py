"""Check the frozen branch-custody source neighbors, independently of lowering."""
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent

if not __debug__:
    raise RuntimeError('evidence validation requires Python assertions; do not use -O or PYTHONOPTIMIZE')


def validate_source(record):
    assert record['status'] == 'passed' and not record['working_changes']
    assert re.fullmatch(r'[0-9a-f]{40}', record['source_revision'])
    assert record['core_tools_built_from'] == record['source_revision']
    assert record['source_only'] is True
    assert all(record[key] is False for key in
               ('surface_lowering', 'reference_execution', 'native_execution'))
    corpus = json.loads((HERE/'rejections.json').read_text())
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
                assert re.fullmatch(r'checked [1-9][0-9]* typed procedures\n', receipt['stdout'])
            else:
                assert receipt['exit_code'] == 1 and not receipt['stdout']
                assert case['diagnostic'] in receipt['stderr']
                assert path+':'+str(lines.index(case['at'])+1)+':' in receipt['stderr']
