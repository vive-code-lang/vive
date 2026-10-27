"""Validate retained resource-forwarding observations against frozen literals."""
import json
from pathlib import Path
import re

from surface.tests.resource_forwarding_fixtures import CORPUS, HERE, cases_for, inputs_for


def expected_reference(entry, case):
    return dict(inputs=inputs_for(entry, case),ok=case['expected']['status']=='returned',
                words=case['expected']['words'],fault=None)


def validate(data):
    assert data['status']=='passed'
    assert data['execution_source']=='e7eda420c4c68db2bda1164750994a4169f318b5'
    assert data['core_tools_built_from']=='b424ee4494f6681c02da8e377746ef11ce5f41c4'
    assert set(data['runs'])=={'clang','gcc'}
    apis=data['apis']
    assert set(apis)=={'alias','explicit'} and apis['alias']==apis['explicit']
    api=apis['alias'];assert api['module']=='entry'
    expected_functions={}
    for entry in CORPUS['entries']:
        module='mirror' if entry=='mirrored' else 'worker'
        params=([['flow',module+'.Flow']] if CORPUS['entries'][entry] is None else [])
        expected_functions[entry]=dict(parameters=params+[['value',module+'.Value']],result=module+'.Report')
    assert api['functions']==expected_functions
    assert api['domains']=={module+'.'+name:([0,4] if name=='Flow' else [0,63])
                           for module in ('worker','mirror') for name in ('Flow','Value','Op','Close','Open')}
    tags=[('Clean',['Value']),('Work',['Op']),('OuterFailed',['Close']),('InnerFailed',['Close']),
          ('WorkOuter',['Op','Close']),('WorkInner',['Op','Close']),('Closers',['Close','Close']),
          ('All',['Op','Close','Close']),('OpenOuter',['Open']),('OpenInner',['Open']),('OpenAndCleanup',['Open','Close'])]
    assert api['sums']=={module+'.Report':[[tag,[module+'.'+field for field in fields]] for tag,fields in tags]
                        for module in ('worker','mirror')}
    comparisons=data['emission_comparisons']
    assert len(comparisons)==20
    assert {(row['compiler'],row['entry'],row['strategy']) for row in comparisons}=={
        (cc,entry,strategy) for cc in ('clang','gcc') for entry in CORPUS['entries']
        for strategy in ('inline','shared')}
    for row in comparisons:
        assert all(row[kind]['identical'] and row[kind]['bytes']>0 for kind in ('core','c'))
        commands={c['label']:c for c in data['runs'][row['compiler']]['commands']}
        for variant in ('alias','explicit'):
            label=f"{variant}-{row['entry']}-{row['strategy']}-O2-export"
            assert row['c']['bytes']==commands[label]['stdout_bytes']
    total_cases=sum(len(cases_for(entry)) for entry in CORPUS['entries'])
    count=2*len(CORPUS['roots'])*total_cases
    assert count==608
    rejection_cases=json.loads((HERE/'rejections.json').read_text())['cases']
    for cc,report in data['runs'].items():
        assert report['status']=='passed' and report['freeze_commit']=='96e6bbd1'
        assert report['core_tools_built_from']==data['core_tools_built_from']
        assert report['source_state_start']==report['source_state_end']
        assert report['source_state_start']['commit']==data['execution_source']
        assert re.fullmatch('[0-9a-f]{40}',report['source_state_start']['tree'])
        assert report['compiler'] and (cc in report['compiler'].lower() or
            cc=='gcc' and 'Free Software Foundation' in report['compiler'])
        assert report['reference_count']==count and report['native_count']==3*count
        commands={row['label']:row for row in report['commands']}
        assert len(commands)==len(report['commands'])==3885
        assert all(row['argv'] for row in report['commands'])
        assert {row['label'] for row in report['commands'] if row['exit_code']!=0}=={case['id'] for case in rejection_cases}|{'missing-library'}|{f'{variant}-{entry}-{strategy}-{grant}' for variant in CORPUS['roots'] for entry in CORPUS['entries'] for strategy in ('inline','shared') for grant in ('ungranted','wrong-grant')}
        ref_labels=set();native_labels=set();grant_labels=set();sanitized_labels=set()
        for variant in CORPUS['roots']:
            for entry in CORPUS['entries']:
                cases=cases_for(entry)
                for strategy in ('inline','shared'):
                    label=f'{variant}-{entry}-{strategy}';ref_labels.add(label)
                    refs=report['reference'][label]
                    assert refs==[dict(id=c['id'],observed=expected_reference(entry,c)) for c in cases]
                    assert commands[label+'-emit']['exit_code']==0
                    assert commands[label+'-check']['exit_code']==0
                    for case in cases:
                        base=label+'-'+case['id']
                        for stage in ('emit','check','reference'):
                            assert commands[base+'-'+stage]['exit_code']==0
                    for profile in ('O0','O2','sanitized'):
                        name=label+'-'+profile;native_labels.add(name)
                        rows=report['native'][name]
                        assert rows==[dict(id=c['id'],observed=c['expected']) for c in cases]
                        assert commands[name+'-export']['exit_code']==0
                        assert commands[name+'-cc']['exit_code']==0
                        for case in cases:
                            execution=name+'-'+case['id'];command=commands[execution]
                            assert command['exit_code']==0 and command['stdout_bytes']>0
                            if profile=='sanitized':
                                assert command['stderr_bytes']==0
                                sanitized_labels.add(execution)
                    for suffix in ('ungranted','wrong-grant'):
                        name=label+'-'+suffix;grant_labels.add(name)
                        assert commands[name]['exit_code']==1 and commands[name]['stdout_bytes']==0
                        assert commands[name]['stderr_bytes']>0
        assert set(report['reference'])==ref_labels and set(report['native'])==native_labels
        assert len(sanitized_labels)==count
        assert len(report['grants'])==len(grant_labels)==40
        assert {row['id'] for row in report['grants']}==grant_labels
        assert all(row['stdout_empty'] for row in report['grants'])
        refusals={row['id']:row['diagnostic'] for row in report['rejections']}
        assert len(refusals)==len(report['rejections'])==len(rejection_cases)
        for case in rejection_cases:
            diagnostic=refusals[case['id']]
            assert diagnostic['code']==case['diagnostic'] and diagnostic['source']==case['target']
            assert diagnostic['line']>0 and diagnostic['column']>0
            assert commands[case['id']]['exit_code']==2 and commands[case['id']]['stdout_bytes']==0
        assert report['missing_library']['code']=='S_UNSUPPORTED'
        assert commands['missing-library']['exit_code']==2
        trap=next(c for c in cases_for('inspected') if c['id']=='trap-flow-3')
        original=next(c for c in cases_for('run') if c['id']=='ordinary-0-distinct')
        controls={row['id']:row for row in report['controls']}
        assert len(controls)==len(report['controls'])==4
        for strategy in ('inline','shared'):
            name='wrong-bound-'+strategy;control=controls[name]
            assert control['admitted'] and control['detected']
            assert control['native']==trap['expected']
            assert control['reference']==expected_reference('ordinary',trap)
            for stage in ('emit','check','observe','model-check','reference'):
                assert commands[name+'-'+stage]['exit_code']==0
            name='wrong-owner-'+strategy;control=controls[name]
            expected={**original['expected'],'words':[0,9,0,0],
                      'events':['open:outer:ok','open:inner:ok','read:inner:ok:9',
                                'close:inner:ok:0','close:outer:ok:0']}
            assert control['admitted'] and control['detected']
            assert control['native']==expected
            assert control['reference']==dict(inputs=[0,2],ok=True,words=[0,9,0,0],fault=None)
            for stage in ('check','observe','model-check','reference'):
                assert commands[name+'-'+stage]['exit_code']==0
    return {'reference_per_compiler':count,'native_per_compiler':3*count,
            'source_refusals':len(rejection_cases),'grant_refusals':40,'admitted_mutations':4}
