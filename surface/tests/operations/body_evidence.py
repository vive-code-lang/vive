"""Reconcile actual public body-source receipts with frozen independent cases."""
import json
from pathlib import Path
import re

from surface.tests.operations.retire.evidence import commands, passed

HERE = Path(__file__).resolve().parent/'composition'


def validate_source(record):
    assert __debug__, 'qualification requires assertions'
    assert record['status']=='passed' and not record['working_changes']
    assert re.fullmatch(r'[0-9a-f]{40}',record['source_revision'])
    corpus=json.loads((HERE/'continuation-source.json').read_text())
    public=json.loads((HERE/'public-source.json').read_text())
    receipts=commands(record,'label'); wanted=set()
    provider='$VIVE_ROOT/core/bench/resource/owned-read/protocol.vive'

    def cli(label, action, case, expected=0, with_provider=True):
        wanted.add(label); row=receipts[label]; argv=row['argv']
        assert argv[:3]==['$VIVE_ROOT/surface/vive',action,'$RUNS/'+case+'/client.vive']
        assert row['exit_code']==expected and not (row['stderr'] if expected==0 else row['stdout'])
        assert '--within' not in argv
        if with_provider:
            assert argv[argv.index('--core-library')+1]==provider
            assert argv[argv.index('--core-query')+1]=='compiled'
            assert argv[argv.index('--lake')+1]=='$LAKE'
        else: assert '--core-library' not in argv
        return row

    assert [r['id'] for r in record['positive']]==[c['id'] for c in corpus['positive']]
    types={'slot':'slice<word>','both':'Read<Both>','notice':'Receipt<Target>',
           'data':'buffer<word>','late':'LateAck','observed':'word','hint':'word'}
    for row,case in zip(record['positive'],corpus['positive']):
        name=case['id']; context=row['contract']
        checked=json.loads(cli(name+'-check','check',name)['stdout'])
        assert checked['status']=='checked' and checked['functions']==1
        assert checked['private_unit_profile']=='private-operation-continuation' and checked['core_admission']=='not-run'
        assert json.loads(cli(name+'-api','api',name)['stdout'])['functions']=={}
        emit=cli(name+'-emit','emit-core-unit',name)
        assert emit['argv'][emit['argv'].index('--output')+1]=='$RUNS/'+name+'/unit.vive'
        assert emit['argv'][emit['argv'].index('--map')+1]=='$RUNS/'+name+'/map.json'
        assert emit['argv'][emit['argv'].index('--entry')+1]=='finish'
        wanted.add(name+'-core'); core=receipts[name+'-core']; passed(core)
        assert core['argv']==['$VIVE_ROOT/core/.lake/build/bin/vive','check','$RUNS/'+name+'/unit.vive']
        for mode in ('structured','source','auto'):
            label=name+'-context-'+mode; wanted.add(label); receipt=receipts[label]; passed(receipt)
            argv=receipt['argv']
            assert argv[1:3]==['$VIVE_ROOT/surface/tools/context.py','$RUNS/'+name+'/client.vive']
            assert argv[argv.index('--format')+1]==mode
            assert argv[argv.index('--core-library')+1]==provider
            assert argv[argv.index('--entry')+1]=='finish'
            result=json.loads(receipt['stdout'])
            assert result.get('functions',result.get('operation_contracts'))['finish']==context
            assert result['validation']=='surface-check-passed'
            assert result['boundaries']['core_admission']=='not-run'
            assert 'libraries unbound' in result['boundaries']['revision']
        observed=case['plan']=='existing explicit branch positive'
        names=['slot','both','notice']+(['observed','late'] if observed else
               ['hint','data','late'] if name=='extra-refusal-word' else ['data','late'])
        ok=['slot','observed','late'] if observed else ['slot','data','late']
        err=['slot','both']+(['hint'] if name=='extra-refusal-word' else [])
        assert context['ordinary_exits']=={'ok':ok,'err':err}
        assert [f['name'] for f in context['roles']]==names
        for f in context['roles']:
            assert f['core_type']==types[f['name']]
            assert f['anchor']==('slot' if f['name'] in ('both','notice','late') else None)
        for edge,expected in [('entry',['slot','both','notice']),('ok',ok),('err',err)]:
            assert [f['name'] for f in context['roles'] if f[edge]]==expected
        assert not context['public'] and context['admission']=='private-operation-continuation'
        assert context['source_target']=='core.target_first' and context['bound_literals']=={'value':0}
        assert context['source_form']=='continuation' and context['body']=='private operation continuations'
        assert context['identity_forwarded_exits']==([] if name=='explicit-refusal' else ['ok'] if name=='extra-refusal-word' else ['err'])
        assert context['declaration']==case['source'].split('\n',1)[1].rstrip()
        maps=row['source_map']
        assert [m['core_line'] for m in maps]==list(range(4,4+len(maps)))
        assert all(m['source']=='client.vive' and m['column']>0 for m in maps)
        assert {m['line'] for m in maps}==({2,3,4,5,6,8} if name=='explicit-refusal' else {2,3,4,5,6} if observed else {2})
    for key,cases,prefix in [('negative',corpus['negative'],'refuse-'),('boundaries',public['negative'],'boundary-')]:
        assert [r['id'] for r in record[key]]==[c['id'] for c in cases]
        for row,case in zip(record[key],cases):
            name=prefix+case['id']
            receipt=cli(name,'check',name,2,case.get('core_library',True))
            diagnostic=json.loads(receipt['stderr'])['diagnostic']
            assert row['diagnostic']==diagnostic
            assert diagnostic['code']==case.get('code',case.get('diagnostic'))
            assert diagnostic['line']>0 and diagnostic['column']>0 and diagnostic['source']=='client.vive'
            if key=='negative': assert diagnostic['line']==case['line']
    for action in ('api','emit-core','emit-core-export','run','build','emit-core-unit'):
        row=cli('tool-'+action,action,'identity-refusal',2)
        assert row['argv'][row['argv'].index('--entry')+1]==('unknown' if action=='emit-core-unit' else 'finish')
        assert json.loads(row['stderr'])['diagnostic']['code']==('S_OPERATION' if action=='emit-core-unit' else 'S_ENTRY')
    assert set(receipts)==wanted and len(receipts)==85
