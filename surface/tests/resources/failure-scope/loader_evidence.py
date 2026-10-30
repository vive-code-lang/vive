"""Fixed evidence gate for the pre-admission standalone loader candidate."""
import json
import re
from .check import admission_corpus, corpus
from .loader_check import API_DOMAINS, API_FUNCTION, SCOPE


def validate(data):
    assert data['status']=='passed' and data['working_changes']==[]
    assert data['scope']==SCOPE and data['public_admission'] is False
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    assert data['source_revision']==data['core_tools_built_from']
    assert data['positive_source_forms']==8 and data['source_refusals']==4
    assert data['core_emissions_admitted']==16 and data['provider_snapshot_commands']==15
    assert data['source_boundaries_checked']
    commands={c['label']:c for c in data['commands']}
    assert len(commands)==len(data['commands'])==60
    _,base=corpus();_,extra=admission_corpus()
    forms={name:f for name,f in {**base,**extra}.items() if f['admission']=='admit'}
    negatives={'imported-marker-body':'worker.vive','root-marker-with-import':'client.vive',
               'public-resource-marker':'client.vive','mixed-private-operation':'client.vive'}
    actions=('check','api','context','inline','shared')
    failures=set(negatives)|{name+'-normal-closed' for name in forms}|{'snapshot-retaining-'+a for a in actions}
    for label,row in commands.items():
        assert row.get('outcome')!='timeout' and row['exit_code']==(2 if label in failures else 0)
        if label.endswith('-normal-closed'):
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
        assert value['report']['ordinary_custody_rechecked'] and not value['report']['public_admission']
        assert value['contexts']['source']['files']=={'client.vive':forms[name]['source']}
        contexts=value['contexts'];assert set(contexts)=={'structured','source','auto'}
        assert len({c['revision'] for c in contexts.values()})==1
        assert all(c['experimental'] and c['public_admission'] is False for c in contexts.values())
        for strategy in ('inline','shared'):
            assert value['emitted'][strategy]['mappings']>0
            assert commands[name+'-'+strategy+'-admit']['argv']==[
                '$VIVE_ROOT/core/.lake/build/bin/vive','check','$RUNS/'+name+'/'+strategy+'.vive']
    assert {r['id'] for r in data['negative']}==negatives.keys() and len(data['negative'])==4
    for name,source in negatives.items():
        value=json.loads(commands[name]['stdout'])
        assert value['diagnostic']['code']=='S_SCOPE' and value['diagnostic']['source']==source
    bounds=json.loads(commands['source-boundaries']['stdout'])
    assert bounds==data['boundaries'] and bounds['stale']['code']=='S_STALE'
    assert bounds['source_unchanged'] and bounds['editor_refusal']=='S_UNSUPPORTED';api(bounds['override_api'])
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
            assert argv[argv.index('--provider')+1]=='$RUNS/snapshot/provider.vive'
            assert argv[-2:]==['--action',action]
            value=json.loads(commands[label]['stdout'])
            if state=='retaining':
                assert value['diagnostic']['code']=='S_LIBRARY' and 'close_choice' in value['diagnostic']['message']
            elif action=='api':api(value)
