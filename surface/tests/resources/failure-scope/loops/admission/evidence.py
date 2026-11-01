"""The old public boundary includes non-admitting editor recovery responses."""
from importlib import import_module
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
closed=import_module('surface.tests.resources.failure-scope.loops.admission.closed')
controls=import_module('surface.tests.resources.failure-scope.loops.controls')
PREFIX='$VIVE_ROOT/surface/tests/resources/failure-scope/loops/admission/'
PROVIDER='$VIVE_ROOT/surface/tests/resources/loops/provider.vive'


def validate_closed(data):
    _validate_tools(data, normal=False)


def validate_normal(data):
    _validate_tools(data, normal=True)


def _validate_tools(data, normal):
    assert data['route']==('normal-loop-public-tools-v1' if normal else 'normal-loop-prechange-closed-v1')
    assert data['status']=='passed' and data['source_dirty'] is False
    assert data['normal_admission'] is normal and data['proposal']=='fcf17d09'
    assert data['output_publications']==(40 if normal else 0)
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    manifest=json.loads((HERE/'cases.json').read_text());commands={r['label']:r for r in data['commands']}
    assert len(commands)==len(data['commands'])==96
    sources=[];wanted=[];inspections=0;refusals=0;admitted=0
    common=['--core-library',PROVIDER,'--core-query','compiled','--lake','$LAKE']
    def command(label,argv,inspection=False,accept=False,code='S_SCOPE'):
        nonlocal inspections,refusals,admitted
        wanted.append(label);row=commands[label];assert row['argv']==argv and 'Traceback' not in row['stderr'] and 'outcome' not in row
        if accept:
            assert row['exit_code']==0 and not row['stderr']
            if label.endswith(('-inline','-shared')):
                assert not row['stdout']
            else:
                reply=json.loads(row['stdout'])
                if inspection:
                    assert reply['validation']=='surface-check-passed' and reply['core_admission']=='not-run'
                    assert reply['revision_scope']=='surface-source-graph-and-core-provider-closure'
                    assert reply['revision'] and reply['provider_revision'] and 'using ' in reply['body']
                elif label.endswith('-context'):
                    assert reply['validation']=='surface-check-passed' and reply['public_admission'] is True
                    assert reply['experimental'] is False and 'using ' in reply['functions'][reply['entry']]['body']
                elif label.endswith('-check'):assert reply['status']=='checked'
                else:
                    assert reply['profile']=='scalar-0' and len(reply['functions'])==1
                    assert reply['domains']==dict(Byte=[0,63],Code=[0,63],Count=[0,3],Mode=[0,5],Total=[0,255])
            admitted+=1
        elif inspection:
            assert row['exit_code']==0 and not row['stderr'];reply=json.loads(row['stdout'])
            assert reply['validation']=='surface-check-failed' and reply['diagnostic']['code']=='S_SCOPE'
            assert reply['core_admission']=='not-run' and reply['revision_scope']=='surface-source-graph-and-core-provider-closure'
            assert reply['body'] and reply['revision'] and reply['provider_revision'];inspections+=1
        else:
            assert row['exit_code']==2 and not row['stdout'] and json.loads(row['stderr'])['diagnostic']['code']==code;refusals+=1
    for family in manifest['positive_families']:
        for policy in family['policies']:
            key=family['id']+'-'+policy;directory='$RUNS/'+key;source=directory+'/input.vive'
            sources.append(dict(id=key,source=controls.scope_source(policy,family['suite']),files={},kind='future-positive'))
            for entry in family['entries']:
                label=key+'-'+entry
                for action,argv in [('check',['$VIVE_ROOT/surface/vive','check',source]),
                    ('api',['$VIVE_ROOT/surface/vive','api',source,'--entry',entry]),
                    ('context',['$VIVE_ROOT/.venv/bin/python','$VIVE_ROOT/surface/tools/context.py',source,'--entry',entry]),
                    ('inspect',['$VIVE_ROOT/surface/vive','edit','inspect',source,'--entry',entry])]:
                    command(label+'-'+action,[*argv,*common],inspection=action=='inspect',accept=normal)
                for calls in ('inline','shared'):
                    command(label+'-'+calls,['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry',entry,'--calls',calls,
                        '--output',directory+'/'+entry+'-'+calls+'.vive','--map',directory+'/'+entry+'-'+calls+'.map.json',*common],accept=normal)
    for case in manifest['refusals']:
        key=case['id'];directory='$RUNS/'+key;source=directory+'/input.vive';text,extra=closed.negative(key)
        sources.append(dict(id=key,source=text,files=extra,kind='future-refusal',future_code=case['code']))
        code=case['code'] if normal else 'S_SCOPE'
        command(key+'-check',['$VIVE_ROOT/surface/vive','check',source,*common],code=code)
        for calls in ('inline','shared'):
            command(key+'-'+calls,['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry','run','--calls',calls,
                '--output',directory+'/'+calls+'.vive','--map',directory+'/'+calls+'.map.json',*common],code=code)
    assert list(commands)==wanted and data['sources']==sources and len(sources)==20
    assert data['refusals']==refusals==(36 if normal else 86)
    assert data['recoverable_inspections']==inspections==(0 if normal else 10)
    if normal:assert data['admitted_operations']==admitted==60


def validate_freshness(data):
    assert data['status']=='passed' and data['source_dirty'] is False
    assert data['route']=='normal-loop-freshness-and-grants-v1'
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    commands={r['label']:r for r in data['commands']}
    assert len(commands)==len(data['commands'])==68
    wanted=set();groups=set()
    for policy in ('keep','replace'):
        prefix=policy+'-'
        def command(suffix,exit_code=0,code=None,diagnostic=False):
            label=prefix+suffix;wanted.add(label);row=commands[label]
            assert row['exit_code']==exit_code and 'outcome' not in row and 'Traceback' not in row['stderr']
            if exit_code:
                assert not row['stdout'] and row['stderr']
                if code:
                    reply=json.loads(row['stderr'])
                    assert (reply['diagnostic']['code'] if diagnostic else reply['code'])==code
                else:assert 'requires host trust' in row['stderr']
            else:assert not row['stderr']
            return row
        before=json.loads(command('inspect')['stdout'])
        after=json.loads(command('inspect-applied')['stdout'])
        applied=json.loads(command('apply')['stdout'])
        assert before['validation']==after['validation']=='surface-check-passed'
        assert before['core_admission']==after['core_admission']==applied['core_admission']=='not-run'
        assert before['revision']!=after['revision']==applied['revision'] and applied['status']=='applied'
        assert after['body']==before['body'].replace('total:Total:=0;','total:Total:=1;',1)
        command('stale-retry',2,'E_STALE')
        for subject in ('private-helper','provider-body','provider-retarget'):
            command(subject+'-stale',2,'E_STALE')
            changed=json.loads(command(subject+'-inspect')['stdout'])
            assert changed['validation']=='surface-check-passed' and changed['core_admission']=='not-run'
            assert changed['revision']!=after['revision'] and changed['body']==after['body']
            if subject=='private-helper':assert changed['provider_revision']==after['provider_revision']
            else:assert changed['provider_revision']!=after['provider_revision']
        command('owner-abandoning-edit',2,'S_RESOURCE',True)
        for strategy in ('inline','shared'):
            stem=strategy+'-';program='$RUNS/'+policy+'/'+strategy+'.vive'
            emitted=command(stem+'emit');assert not emitted['stdout']
            assert emitted['argv'][1:3]==['emit-core-export','$RUNS/'+policy+'/client.vive']
            assert emitted['argv'][emitted['argv'].index('--calls')+1]==strategy
            checked=command(stem+'Core-check')
            assert checked['argv']==['$VIVE_ROOT/core/.lake/build/bin/vive','check',program]
            export=['$VIVE_ROOT/core/.lake/build/bin/nativeC','export',program,'surface_export','vive_loop']
            assert command(stem+'ungranted',1)['argv']==export
            assert command(stem+'wrong-grant',1)['argv']==export+['--trust-foreign-module','$RUNS/'+policy+'/client.vive']
            granted=command(stem+'granted');assert granted['stdout_bytes']>0
            assert granted['argv']==export+['--trust-foreign-module','$RUNS/'+policy+'/provider.vive']
        command('retained-finalizer-valid-Core')
        for name,code in [('pending-duty','S_OPERATION'),('private-operation-mix','S_SCOPE'),
                ('retained-finalizer','S_LIBRARY'),('different-error-domain','S_SCOPE')]:
            for action in ('check','inline','shared'):command(name+'-'+action,2,code,True)
        for name in ('authored-loop-edit-and-stale-retry','private-helper-invalidates-revision',
                'provider-body-invalidates-revision','same-bytes-provider-retarget-invalidates-revision',
                'unsafe-loop-edit-never-publishes','both-Core-exports-require-exact-provider-grant',
                'pending-duty','private-operation-mix','retained-finalizer','different-error-domain'):
            groups.add((policy,name))
    assert set(commands)==wanted
    seen=set()
    for row in data['cases']:
        key=row['policy'],row['id'];assert key not in seen and row['status']=='passed';seen.add(key)
        if row['id']=='authored-loop-edit-and-stale-retry':
            assert row['source']==controls.scope_source(row['policy'],'baseline').replace('total:Total:=0;','total:Total:=1;',1)
        if row['id']=='same-bytes-provider-retarget-invalidates-revision':assert row['old_target_unchanged'] is True
        if 'output_publications' in row:assert row['output_publications']==0
        if 'refused_exports' in row:assert row['refused_exports']==4
    assert seen==groups


def validate_artifacts(data):
    assert data['status']=='passed' and data['source_dirty'] is False
    assert data['route']=='normal-loop-matched-artifacts-v1' and data['whole_agent_gate'] is False
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    assert re.fullmatch('[0-9a-f]{40}',data['core_tools_built_from'])
    assert set(data['qualification_sources'])=={'explicit','normal'}
    for pin in data['qualification_sources'].values():assert re.fullmatch('[0-9a-f]{40}',pin)
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==48
    wanted=set();seen=set()
    for row in data['native']:
        key=row['policy'],row['strategy'],row['entry'];assert key not in seen;seen.add(key)
        label='-'.join(key)
        for name in ('explicit','normal'):
            prefix=name+'-'+label+'-';receipts={}
            for action,argv in [('sections',['size','-A','-d']),('symbols',['nm','-S','--size-sort']),('dependencies',['readelf','-d'])]:
                wanted.add(prefix+action);command=commands[prefix+action]
                assert command['exit_code']==0 and not command['stderr']
                assert command['argv']==argv+['$'+name.upper()+'_RUNS/native/'+label+'/O2']
                receipts[action]=command['stdout']
            sections={f[0]:int(f[1]) for line in receipts['sections'].splitlines()
                if len(f:=line.split())==3 and f[0].startswith('.') and f[1].isdigit()}
            exported=next(int(line.split()[1],16) for line in receipts['symbols'].splitlines()
                if len(line.split())==4 and line.split()[3]=='vive_loop')
            assert row[name]['text_bytes']==sections['.text'] and row[name]['export_bytes']==exported
            assert row[name]['needed']==re.findall(r'\(NEEDED\).*?\[([^]]+)\]',receipts['dependencies'])
            assert row[name]['elf_bytes']>0 and row[name]['c_bytes']>0
        assert row['normal']['text_bytes']<=row['explicit']['text_bytes']
        assert row['normal']['needed']==row['explicit']['needed']
    assert set(commands)==wanted
    assert seen=={(p,s,e) for p in ('keep','replace') for s in ('inline','shared') for e in ('run','early')}
    assert data['size_gate']==dict(no_text_regression=True)
