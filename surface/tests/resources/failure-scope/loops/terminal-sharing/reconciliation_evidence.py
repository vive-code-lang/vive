"""Reconciliation preserves all old receipts without claiming fresh execution."""
import importlib
import json
from pathlib import Path
import re

runtime=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
receiver=importlib.import_module('surface.tests.resources.failure-scope.loops.terminal-sharing.reconcile')
PUBLIC=Path(__file__).resolve().parents[6]/'docs/research/results/module-failure-loops/terminal-sharing'


def validate(data):
    assert data['status']=='passed' and data['route']=='terminal-core-reconciliation-v1' and data['source_dirty'] is False
    assert data['runtime_reexecuted'] is False
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==702
    wanted=[];priors=[];counts=dict(admissions=0,declarations=0,exact_c=0,normal_refusals=0)
    for name in receiver.NAMES:
        old=runtime.expand(json.loads((PUBLIC/(name+'.json')).read_text()));runtime.validate(old)
        priors.append(dict(name=name,source=old['source_revision'],core_tools=old['core_tools_built_from']))
        for before in old['commands']:
            label=before['label'];kind=('refusal' if label.startswith('normal-closed-') else 'admit' if label.endswith('-check')
                else 'declaration' if label.endswith('-declarations') else 'export' if label.endswith('-export') else None)
            if kind is None:continue
            key=name+'-'+label;wanted.append(key);row=commands[key]
            assert row['argv']==[v.replace('$RUNS','$PRIOR/'+name) for v in before['argv']] and 'outcome' not in row
            if kind=='refusal':
                assert row['exit_code']==2 and row['stdout_bytes']==0
                expected=json.loads(before['stderr'])['diagnostic'];actual=json.loads(row['stderr'])['diagnostic']
                assert {k:v for k,v in expected.items() if k!='message'}=={k:v for k,v in actual.items() if k!='message'}
                assert actual['code']=='S_SCOPE' and 'loops' in actual['message'];counts['normal_refusals']+=1
            else:
                assert row['exit_code']==0 and not row['stderr']
                if kind=='declaration':
                    index=row['stdout_receipt'];assert type(index) is int and 0<=index<len(data['stdout_pool'])
                    text=data['stdout_pool'][index].replace('$PRIOR/'+name,'$RUNS')
                    assert json.loads(text)==json.loads(before['stdout']);counts['declarations']+=1
                elif kind=='export':assert row['stdout_bytes']==before['stdout_bytes'];counts['exact_c']+=1
                else:assert row['stdout_bytes']==len(before['stdout'].encode());counts['admissions']+=1
    assert list(commands)==wanted and data['prior']==priors
    assert counts==dict(admissions=356,declarations=268,exact_c=56,normal_refusals=22)
    assert {k:data[k] for k in counts}==counts
