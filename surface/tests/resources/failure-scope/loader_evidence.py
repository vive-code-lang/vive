"""Fixed evidence gate for the pre-admission standalone loader candidate."""
import json
import re
from .evidence import custody_checked
from .check import admission_corpus, corpus
from .loader_check import API_DOMAINS, API_FUNCTION, NATIVE_SCOPE, SCOPE


def validate(data):
    _validate(data, normal=False)


def validate_normal(data):
    _validate(data, normal=True)


def _validate(data, normal):
    lean = data.get('surface_frontend') == 'lean'
    assert data['status']=='passed' and data['working_changes']==[]
    assert data['scope']==('Normal Surface CLI/API/context/provider qualification; finite evidence only.' if normal else NATIVE_SCOPE if lean else SCOPE)
    assert data['public_admission'] is normal
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    assert data['source_revision']==data['core_tools_built_from']
    assert data['positive_source_forms']==8 and data['source_refusals']==4
    assert data['core_emissions_admitted']==16 and data['provider_snapshot_commands']==15
    assert data['source_boundaries_checked']
    commands={c['label']:c for c in data['commands']}
    assert len(commands)==len(data['commands'])==(108 if normal else 60)
    _,base=corpus();_,extra=admission_corpus()
    forms={name:f for name,f in {**base,**extra}.items() if f['admission']=='admit'}
    negatives={'imported-marker-body':'worker.vive','root-marker-with-import':'client.vive',
               'public-resource-marker':'client.vive','mixed-private-operation':'client.vive'}
    actions=('check','api','context','inline','shared')
    failures=set(negatives)|(set() if normal or lean else {name+'-normal-closed' for name in forms})|{'snapshot-retaining-'+a for a in actions}
    for label,row in commands.items():
        assert row.get('outcome')!='timeout' and row['exit_code']==(2 if label in failures else 0)
        if normal and label in failures:
            assert not row['stdout'] and json.loads(row['stderr'])['status']=='rejected'
        elif label.endswith('-normal-closed'):
            assert not row['stdout']
            assert json.loads(row['stderr'])['diagnostic']['code']=='S_UNSUPPORTED'
        else:assert not row['stderr']
    def api(value):
        assert value['functions']==API_FUNCTION and value['domains']==API_DOMAINS
        assert 'resources' not in value
    assert {r['id'] for r in data['positive']}==forms.keys() and len(data['positive'])==8
    for row in data['positive']:
        name=row['id'];assert row['receipt']==name+'-loader'
        receipt=commands[row['receipt']]
        assert receipt['argv'][1:3]==['$VIVE_ROOT/surface/tests/resources/failure-scope/loader.py',
                                      '$RUNS/'+name+'/client.vive']
        value=json.loads(receipt['stdout']);api(value['api'])
        assert value['status']=='experimental-loader-qualified' and value['source_unchanged']
        assert custody_checked(value['report']) and value['report']['public_admission'] is normal
        assert value['contexts']['source']['files']=={'client.vive':forms[name]['source']}
        contexts=value['contexts'];assert set(contexts)=={'structured','source','auto'}
        assert len({c['revision'] for c in contexts.values()})==1
        assert all(c['experimental'] is (not normal) and c['public_admission'] is normal for c in contexts.values())
        for strategy in ('inline','shared'):
            assert value['emitted'][strategy]['mappings']>0
            assert commands[name+'-'+strategy+'-admit']['argv']==[
                '$VIVE_ROOT/core/.lake/build/bin/vive','check','$RUNS/'+name+'/'+strategy+'.vive']
        if lean and not normal:
            public=commands[name+'-normal-check']
            assert public['argv'][1:3]==['check','$RUNS/'+name+'/client.vive']
            assert json.loads(public['stdout'])['status']=='checked'
        if normal:
            assert '--normal' in receipt['argv']
            for action in ('check','api','inline','shared'):
                cmd=commands[name+'-normal-'+action]
                expected='emit-core-export' if action in ('inline','shared') else action
                assert cmd['argv'][:3]==['$VIVE_ROOT/surface/vive',expected,'$RUNS/'+name+'/client.vive']
                if action=='api':api(json.loads(cmd['stdout']))
            for mode in ('structured','source','auto'):
                cmd=commands[name+'-context-'+mode]
                assert cmd['argv'][1]=='$VIVE_ROOT/surface/tools/context.py'
                assert cmd['argv'][-2:]==['--format',mode]
                assert json.loads(cmd['stdout'])==contexts[mode]
    assert {r['id'] for r in data['negative']}==negatives.keys() and len(data['negative'])==4
    for name,source in negatives.items():
        value=json.loads(commands[name]['stderr' if normal else 'stdout'])
        wanted='S_VISIBILITY' if lean and name in ('imported-marker-body','root-marker-with-import') else 'S_SCOPE'
        assert value['diagnostic']['code']==wanted and value['diagnostic']['source']==source
    bounds=json.loads(commands['source-boundaries']['stdout'])
    assert bounds==data['boundaries'] and bounds['stale']['code']=='S_STALE'
    assert bounds['source_unchanged'] and bounds['editor_refusal']==('E_STALE' if normal or lean else 'S_UNSUPPORTED');api(bounds['override_api'])
    snapshots={(r['state'],r['action']):r for r in data['snapshots']}
    assert len(snapshots)==len(data['snapshots'])==15
    for state in ('consuming','retaining','restored'):
        interface=json.loads(commands['snapshot-'+state+'-declarations']['stdout'])
        owner=next(p for p in interface['procedures'] if p['name']=='close_choice')['formals'][0]
        assert owner['entry'] and not owner['ok'] and owner['err']==(state=='retaining')
        assert commands['snapshot-'+state+'-core-check']['argv']==[
            '$VIVE_ROOT/core/.lake/build/bin/vive','check','$RUNS/snapshot/provider.vive']
        for action in actions:
            row=snapshots[state,action];label='snapshot-'+state+'-'+action;assert row['receipt']==label
            argv=commands[label]['argv'];assert argv[2]=='$RUNS/snapshot/client.vive'
            if normal:
                assert argv[argv.index('--core-library')+1]=='$RUNS/snapshot/provider.vive'
                if action=='context':assert argv[1]=='$VIVE_ROOT/surface/tools/context.py'
                else:assert argv[:2]==['$VIVE_ROOT/surface/vive','emit-core-export' if action in ('inline','shared') else action]
            else:
                assert argv[argv.index('--provider')+1]=='$RUNS/snapshot/provider.vive'
                assert argv[-2:]==['--action',action]
            raw=commands[label]['stderr' if normal and state=='retaining' else 'stdout']
            value=json.loads(raw) if raw else None
            if state=='retaining':
                assert value['diagnostic']['code']=='S_LIBRARY' and 'close_choice' in value['diagnostic']['message']
            elif action=='api':api(value)
