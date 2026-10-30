"""Retain alias and timing observations without turning them into broader claims."""
import importlib
import json
from pathlib import Path
import re
import statistics
HERE=Path(__file__).resolve().parent
parent=importlib.import_module('surface.tests.temporary-words.evidence')


def validate_mutations(data):
    assert data['format']=='lazy-local-mutations-v1' and data['status']=='passed'
    assert data['oracle_freeze']=='2a430402'
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    rows=parent.receipts(data);controls={r['mutation']:r for r in data['controls']}
    assert len(controls)==len(data['controls'])==4
    refused={'missing-helper-output','missing-first-definition'}
    for label,row in rows.items():
        bad=label in {name+'-admit' for name in refused}
        assert row['exit_code']==(1 if bad else 0) and bool(row['stderr'])==bad
    for name in refused:
        assert controls[name]==dict(mutation=name,admitted=False,detected=True)
        assert 'not definitely live' in rows[name+'-admit']['stderr']
    cases=json.loads((HERE/'alias-cases.json').read_text())['cases']
    original=[dict(**{k:c[k] for k in ('inputs','ok','words')},fault=None) for c in cases]
    for name in ('baseline','early-output-zero'):
        wrong=name!='baseline'
        expected=[dict(r,words=[0,0]) if wrong and i in (1,2,3) else r for i,r in enumerate(original)]
        assert controls[name]==dict(mutation=name,admitted=True,detected=wrong,different_inputs=[cases[i]['inputs'] for i in (1,2,3)] if wrong else [])
        actual=[json.loads(line) for line in rows[name+'-reference']['stdout'].splitlines()];assert actual==expected
        for mode in parent.MODES:
            assert [json.loads(line) for line in rows[name+'-'+mode+'-run']['stdout'].splitlines()]==expected
            if mode=='sanitized':assert '-fno-sanitize-recover=all' in rows[name+'-'+mode+'-build']['argv']


def validate_timing(data):
    assert data['status']=='passed' and data['rounds']>=7
    assert data['arms']['before']['qualification_route']=='temporary-words-v1'
    assert data['arms']['after']['qualification_route']=='lazy-scalar-v1'
    ids={a+'-'+p+'-'+s for a in ('before','after') for p in ('replacement','preservation') for s in ('core-check','core-to-c','clang-O2')}
    commands={r['id']:r for r in data['commands']};assert commands.keys()==ids and len(data['commands'])==12
    seen=set()
    for row in data['runs']:
        key=(row['id'],row['round']);assert key not in seen;seen.add(key)
        assert row['exit_code']==0 and row['elapsed_ns']>0 and row['child_cpu_seconds']>=0
    assert seen=={(key,i) for key in ids for i in range(data['rounds'])}
    assert data['summary'].keys()==ids
    for key in ids:
        times=[r['elapsed_ns'] for r in data['runs'] if r['id']==key]
        assert data['summary'][key]==dict(median_ns=statistics.median(times),min_ns=min(times),max_ns=max(times))
        assert commands[key]['core_bytes']>0 and commands[key]['c_bytes']>0 and commands[key]['fixture_elf_bytes']>0
