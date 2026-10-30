"""Check retained temporary-word receipts against the independent literal cases."""
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
MODES=('O0','O2','sanitized')


def corpus(suite):
    if suite=='loops':path=HERE/'cases.json'
    elif suite=='lazy-locals':path=HERE/'lazy-locals/cases.json'
    elif suite=='result-alias':path=HERE/'lazy-locals/alias-cases.json'
    elif suite=='singletons':path=HERE.parent/'libraries/singletons/cases.json'
    else:
        assert suite in ('consumed-ok','consumed-err','consumed-both')
        path=HERE.parent/'libraries/writeback/cases.json'
    data=json.loads(path.read_text())
    if suite not in ('loops','lazy-locals','result-alias'):
        data['cases']=[dict(entry=c['entry'],inputs=c['inputs'],ok=c['expected']['status']=='returned',
            words=c['expected'].get('words',[]),fault=False) for c in data['cases']]
    if suite=='singletons':data['dimensions']={entry:(1,2) for entry in ('none','finish','success_only','repeat')}
    return data


def receipts(data):
    rows={r['label']:r for r in data['commands']}
    assert len(rows)==len(data['commands'])
    return rows


def validate_scalar(data):
    suite=data.get('suite','loops');cases=corpus(suite)
    assert data['status']=='passed' and data['working_changes']==[]
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    assert data['source_revision']==data['core_tools_built_from']
    freeze='2a430402' if suite=='result-alias' else '436628b4' if suite=='lazy-locals' else 'e80a1b94' if suite=='loops' else 'retained-preimplementation-singleton-corpus' if suite=='singletons' else 'a1f42e43'
    assert data['oracle_freeze']==freeze
    assert data['emitter'] in ('baseline','temporary','lazy','terminal')
    assert data['reference_observations']==2*len(cases['cases'])
    assert data['native_observations']==6*len(cases['cases'])
    rows=receipts(data)
    assert all(r['exit_code']==0 and not r['stderr'] for r in rows.values())
    runs={(r['strategy'],r['entry']):r for r in data['runs']}
    assert len(runs)==len(data['runs'])==2*len(cases['dimensions'])
    for strategy in ('inline','shared'):
        for entry in cases['dimensions']:
            label=strategy+'-'+entry;run=runs[strategy,entry]
            selected=[c for c in cases['cases'] if c['entry']==entry]
            wanted=[{k:c[k] for k in ('inputs','ok','words','fault')} for c in selected]
            emitted=rows[label+'-emit'];argv=emitted['argv']
            if data['emitter']=='baseline':assert argv[:2]==['$VIVE_ROOT/surface/vive','emit-core-export']
            else:
                assert argv[1]=='$VIVE_ROOT/surface/tests/temporary-words/emit.py'
                value=json.loads(emitted['stdout'])
                assert value['temporary_outputs'] and value['source_admission']=='normal'
                assert bool(value.get('lazy_locals'))==(data['emitter']=='lazy')
                assert bool(value.get('omit_scratch_drops'))==(data['emitter']=='terminal')
            assert argv[argv.index('--entry')+1]==entry and argv[argv.index('--calls')+1]==strategy
            assert rows[label+'-admit']['argv'][:2]==['$VIVE_ROOT/core/.lake/build/bin/vive','check']
            ref=rows[label+'-reference']
            assert ref['argv'][1:4]==['env','lean','--run']
            assert ref['argv'][4]=='$VIVE_ROOT/surface/tests/results/Reference.lean'
            actual=[json.loads(line) for line in ref['stdout'].splitlines()]
            assert [dict(**{k:r[k] for k in ('inputs','ok','words')},fault=r['fault'] is not None) for r in actual]==wanted
            assert run['core_bytes']>0 and run['c_bytes']==rows[label+'-export']['stdout_bytes']
            for mode in MODES:
                actual=[json.loads(line) for line in rows[label+'-'+mode+'-run']['stdout'].splitlines()]
                assert actual==[dict(r,fault=None) for r in wanted]
                build=rows[label+'-'+mode+'-build']['argv']
                assert build[0]=='clang-18'
                if mode=='sanitized':assert '-fsanitize=address,undefined' in build and '-fno-sanitize-recover=all' in build
                text=next(int(s.split()[1]) for s in rows[label+'-'+mode+'-size']['stdout'].splitlines() if s.startswith('.text '))
                assert run['sizes'][mode]['text_bytes']==text


def validate_mutations(data):
    assert data['format']=='temporary-word-mutations-v1' and data['status']=='passed'
    assert data['oracle_freeze']=='e80a1b94'
    assert all(re.fullmatch('[0-9a-f]{40}',data[k]) for k in ('source_revision','core_tools_built_from'))
    rows=receipts(data)
    controls={(r['strategy'],r['mutation']):r for r in data['controls']}
    assert len(controls)==len(data['controls'])==12
    cases=[c for c in corpus('loops')['cases'] if c['entry']=='choose']
    wanted=[{k:c[k] for k in ('inputs','ok','words','fault')} for c in cases]
    refused={strategy+'-'+name+'-admit' for strategy in ('inline','shared') for name in ('missing-drop','missing-restore')}
    for label,row in rows.items():
        assert row['exit_code']==(1 if label in refused else 0)
        assert bool(row['stderr'])==(label in refused)
    for strategy in ('inline','shared'):
        for name in ('baseline','missing-snapshot','missing-drop','missing-restore','missing-guard','early-guard'):
            label=strategy+'-'+name;control=controls[strategy,name]
            assert rows[label+'-admit']['argv'][:2]==['$VIVE_ROOT/core/.lake/build/bin/vive','check']
            if label+'-admit' in refused:
                assert control['admitted'] is False and control['detected'] is True
                continue
            wrong=name in ('missing-snapshot','missing-guard')
            assert control['admitted'] is True and control['detected'] is wrong and control['equivalent_control'] is not wrong
            ref=[json.loads(line) for line in rows[label+'-reference']['stdout'].splitlines()]
            actual=[dict(**{k:r[k] for k in ('inputs','ok','words')},fault=r['fault'] is not None) for r in ref]
            assert len(actual)==len(wanted)
            differences=[i for i,(a,b) in enumerate(zip(actual,wanted)) if a!=b]
            assert bool(differences)==wrong and control['different_cases']==[cases[i]['inputs'] for i in differences]
            for mode in MODES:
                native=[json.loads(line) for line in rows[label+'-'+mode+'-run']['stdout'].splitlines()]
                assert len(native)==len(wanted)
                assert [i for i,(a,b) in enumerate(zip(native,[dict(r,fault=None) for r in wanted])) if a!=b]==differences
                if mode=='sanitized':assert '-fno-sanitize-recover=all' in rows[label+'-'+mode+'-build']['argv']


def validate_owners(data,*,lazy=False):
    import importlib.util
    spec=importlib.util.spec_from_file_location('temporary_spec_evidence',ROOT/'scripts/spec_evidence.py')
    helpers=importlib.util.module_from_spec(spec);spec.loader.exec_module(helpers)
    assert data['format']==('lazy-scalar-owner-replays-v1' if lazy else 'temporary-word-owner-replays-v1')
    assert re.fullmatch('[0-9a-f]{40}',data['core_tools_built_from'])
    assert set(data['runs'])=={'retained','retained-guard','owner-loops'}
    for name,run in data['runs'].items():
        assert run['experimental_emission']==('lazy-scalar-v1' if lazy else 'temporary-words-v1')
        assert run['status']=='passed' and run['passed'] and run['generated_from_surface']
        assert re.fullmatch('[0-9a-f]{40}',run['git_base'])
        if name.startswith('retained'):
            base=HERE.parent/'transitions'
            cases=json.loads((base/'outcomes/cases.json').read_text())['cases']
            cases+=json.loads((base/'retained/cases.json').read_text())['additional_cases']
            refusals=json.loads((base/'retained/rejections.json').read_text())['cases']
            if name=='retained-guard':cases=json.loads((base/'retained/guard-cases.json').read_text())['cases']
            assert run['client']=='retained'
            helpers.check_transition_run(run,cases,refusals,'base' if name=='retained' else name)
            continue
        base=HERE.parent/'resources/loops'
        cases=json.loads((base/'cases.json').read_text())['cases']
        refusals=json.loads((base/'rejections.json').read_text())['cases']
        assert run['case_count']==len(cases)
        assert run['require_clean_source'] and run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['tracked_clean'] and run['source_state_start']['commit']==run['git_base']
        expected=[];tags={'Ok':0,'Read':1,'Cleanup':2,'Both':3,'Open':4}
        for strategy in ('inline','shared'):
            for entry in ('run','early'):
                selected=[c for c in cases if c['entry']==entry]
                for c in selected:
                    e=c['expected'];words=[]
                    if e['status']=='returned':
                        tag=tags[e['variant']]
                        words=[tag,e['primary'] if tag==3 else e['error'] if tag else e['value'],e['secondary'] if tag==3 else 0]
                    expected.append(dict(strategy=strategy,entry=entry,id=c['id'],observed=dict(inputs=c['inputs'],ok=e['status']=='returned',words=words,fault=None)))
                for mode in MODES:
                    assert run['native'][strategy+'-'+entry+'-'+mode]==[dict(id=c['id'],observed=c['expected']) for c in selected]
        assert run['reference']==expected and len(run['native'])==12
        denied={c['id']:c for c in run['rejections']}
        assert len(denied)==len(run['rejections'])==len(refusals)+8
        for case in refusals:assert denied[case['id']]['diagnostic']['code']==case['diagnostic']
        for strategy in ('inline','shared'):
            for entry in ('run','early'):
                for grant in ('ungranted','wrong-grant'):assert denied[strategy+'-'+entry+'-'+grant]['stdout_empty']
        assert len(run['controls'])==1
        control=run['controls'][0];original=next(c['expected'] for c in cases if c['id']=='break-preserves-reader')
        assert control['id']=='include-value-after-break' and control['admitted'] and control['detected']
        assert control['observed']==dict(original,value=5) and original['value']!=5
