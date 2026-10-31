"""Validate the unchanged single-export baseline against frozen literal cases."""
import json
from pathlib import Path
import re
from copy import deepcopy

from .baseline import MODES

HERE=Path(__file__).resolve().parent
PREFIX='$VIVE_ROOT/surface/tests/export-groups/'
BIN='$VIVE_ROOT/core/.lake/build/bin/'


def scenarios():
    plain=json.loads((HERE/'cases.json').read_text())
    modules=json.loads((HERE/'modules/cases.json').read_text())
    result=[('plain',PREFIX+'program.vive',plain['cases']),('modules',PREFIX+'modules/entry.vive',modules['cases'])]
    result.extend((c['id'],'$RUNS/source-'+c['id']+'/entry.vive',
        [{k:c[k] for k in ('entry','input','ok','words')}]) for c in modules['changed_bodies'])
    return result


def validate_baseline(data):
    assert data['route']=='normal-single-export-group-controls-v1' and data['status']=='passed'
    assert data['source_dirty'] is False and data['normal_group_admission'] is False and data['freeze']=='ffc635ff'
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==357
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row and '--trust-foreign-module' not in row['argv']
    wanted={'compiler-version'};subjects=[];runs=[]
    for scenario,source,cases in scenarios():
        for calls in ('inline','shared'):
            for entry in dict.fromkeys(r['entry'] for r in cases):
                label=scenario+'-'+calls+'-'+entry;directory='$RUNS/'+label
                selected=[r for r in cases if r['entry']==entry];width=2 if entry=='classify' else 1
                wanted.update(label+s for s in ('-api','-emit','-admit','-reference','-export'))
                api=json.loads(commands[label+'-api']['stdout'])
                assert api['profile']=='scalar-0' and set(api['functions'])=={entry}
                assert commands[label+'-api']['argv']==['$VIVE_ROOT/surface/vive','api',source,'--entry',entry]
                assert commands[label+'-emit']['argv']==['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry',entry,
                    '--calls',calls,'--output',directory+'/program.vive','--map',directory+'/program.map.json']
                assert not commands[label+'-emit']['stdout']
                assert commands[label+'-admit']['argv']==[BIN+'vive','check',directory+'/program.vive']
                assert commands[label+'-reference']['argv']==['$LAKE','env','lean','--run',PREFIX+'Reference.lean',
                    directory+'/program.vive',*[str(r['input']) for r in selected]]
                assert commands[label+'-reference']['cwd']=='$VIVE_ROOT/core'
                observed=[json.loads(line) for line in commands[label+'-reference']['stdout'].splitlines()]
                assert observed==[{k:r[k] for k in ('ok','words')} for r in selected]
                assert commands[label+'-export']['argv']==[BIN+'nativeC','export',directory+'/program.vive','surface_export','vive_export']
                assert commands[label+'-export']['stdout_bytes']>0
                subject=next(r for r in data['subjects'] if r['subject']==label)
                assert subject['mappings']['source']==Path(source).name and subject['mappings']['mappings']
                subjects.append(dict(subject=label,scenario=scenario,calls=calls,entry=entry,api=api,
                    mappings=subject['mappings'],cases=selected,outputs=width))
                for mode,flags in MODES.items():
                    binary=directory+'/'+mode;wanted.add(label+'-'+mode+'-build')
                    assert commands[label+'-'+mode+'-build']['argv']==['clang-18','-std=c11',*flags,
                        '-DOUTPUTS='+str(width),'-I','$VIVE_ROOT/core/runtime',directory+'/generated.c',PREFIX+'observe.c','-o',binary]
                    for row in selected:
                        command=label+'-'+mode+'-'+str(row['input']);wanted.add(command)
                        assert commands[command]['argv']==[binary,str(row['input'])]
                        actual=json.loads(commands[command]['stdout']);assert actual=={k:row[k] for k in ('ok','words')}
                        runs.append(dict(subject=label,mode=mode,input=row['input'],observed=actual))
    assert set(commands)==wanted and data['subjects']==subjects and data['runs']==runs
    assert data['admissions']==16 and data['reference_observations']==76 and data['native_observations']==228


def expand_flow(archived):
    if 'format' not in archived:return deepcopy(archived)
    assert archived['format']=='pure-export-flow-delta-v1' and archived['base']=='normal.json'
    assert set(archived['changes'])=={'source_revision','core_tools_built_from'}
    base=json.loads((HERE.parents[2]/'docs/research/results/export-groups/normal.json').read_text())
    assert 'format' not in base
    return {**base,**archived['changes']}


def validate_flow(data):
    data=expand_flow(data)
    assert data['route']=='pure-export-group-flow-v1' and data['status']=='passed'
    assert data['source_dirty'] is False and data['freeze']=='ffc635ff' and data['whole_agent_gate'] is False
    assert data['mode'] in ('candidate','normal') and data['normal_group_admission']==(data['mode']=='normal')
    assert data['normal_byte_admission'] is False
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    baseline=json.loads((HERE.parents[2]/'docs/research/results/export-groups/single-baseline.json').read_text())
    validate_baseline(baseline);previous={r['subject']:r for r in baseline['subjects']}
    assert data['baseline_source']==baseline['source_revision']
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==340
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row and '--trust-foreign-module' not in row['argv']
    wanted=set();groups=[];subjects=[];runs=[]
    for scenario,source,cases in scenarios():
        for calls in ('inline','shared'):
            label=scenario+'-'+calls;entries=list(dict.fromkeys(r['entry'] for r in cases));directory='$RUNS/'+label
            wanted.update((label+'-emit',label+'-inspect'))
            prefix=(['$VIVE_ROOT/.venv/bin/python','$VIVE_ROOT/surface/tools/export_groups.py'] if data['mode']=='candidate'
                else ['$VIVE_ROOT/surface/vive','emit-core-exports'])
            assert commands[label+'-emit']['argv']==[*prefix,source,'--calls',calls,'--output-dir',directory,
                *[v for e in entries for v in ('--entry',e)]]
            assert commands[label+'-inspect']['argv']==['$VIVE_ROOT/surface/vive','edit','inspect',source,'--entry',entries[0]]
            group=next(r for r in data['groups'] if r['group']==label);manifest=group['manifest']
            reply=json.loads(commands[label+'-emit']['stdout']);revision=json.loads(commands[label+'-inspect']['stdout'])['revision']
            assert group['reply']==reply and group['independent_revision']==manifest['revision']==reply['revision']==revision
            assert re.fullmatch('[0-9a-f]{40}',revision)
            assert reply['status']==manifest['status']=='emitted-core-exports' and reply['profile']==manifest['profile']=='scalar-0'
            assert reply['core_admission']==manifest['core_admission']=='not-run' and reply['entries']==entries
            assert reply['output_dir']==directory and reply['manifest']=='manifest.json' and manifest['schema_version']==1
            assert manifest['calls']==calls and manifest['source']==Path(source).name
            assert [p['entry'] for p in manifest['entries']]==entries
            groups.append(group)
            for index,product in enumerate(manifest['entries']):
                entry=product['entry'];subject=label+'-'+entry;selected=[r for r in cases if r['entry']==entry]
                stem=str(index)+'-'+entry;program=directory+'/'+stem+'.vive'
                assert product==dict(entry=entry,core=stem+'.vive',source_map=stem+'.map.json',
                    core_entry='surface_export',api=previous[subject]['api'])
                wanted.update(subject+s for s in ('-admit','-reference','-export'))
                assert commands[subject+'-admit']['argv']==[BIN+'vive','check',program]
                assert commands[subject+'-reference']['argv']==['$LAKE','env','lean','--run',PREFIX+'Reference.lean',
                    program,*[str(r['input']) for r in selected]]
                assert [json.loads(l) for l in commands[subject+'-reference']['stdout'].splitlines()]==[{k:r[k] for k in ('ok','words')} for r in selected]
                assert commands[subject+'-export']['argv']==[BIN+'nativeC','export',program,'surface_export','vive_export']
                assert commands[subject+'-export']['stdout_bytes']>0
                subjects.append(dict(subject=subject,exact_api_map=True,exact_core=True,exact_c=True,admitted=True))
                for mode,flags in MODES.items():
                    binary=directory+'/'+entry+'-'+mode;wanted.add(subject+'-'+mode+'-build')
                    assert commands[subject+'-'+mode+'-build']['argv']==['clang-18','-std=c11',*flags,
                        '-DOUTPUTS='+str(previous[subject]['outputs']),'-I','$VIVE_ROOT/core/runtime',directory+'/'+entry+'.c',PREFIX+'observe.c','-o',binary]
                    for row in selected:
                        command=subject+'-'+mode+'-'+str(row['input']);wanted.add(command)
                        assert commands[command]['argv']==[binary,str(row['input'])]
                        observed=json.loads(commands[command]['stdout']);assert observed=={k:row[k] for k in ('ok','words')}
                        runs.append(dict(subject=subject,mode=mode,input=row['input'],observed=observed))
    assert set(commands)==wanted and data['groups']==groups and data['subjects']==subjects and data['runs']==runs
    assert all(data[k]==16 for k in ('admissions','exact_core','exact_c'))
    assert data['reference_observations']==76 and data['native_observations']==228


def validate_refusals(data,*,bundle=False):
    assert data['route']=='pure-export-group-refusals-v1' and data['status']=='passed' and data['source_dirty'] is False
    assert data['mode'] in ('candidate','normal') and data['normal_group_admission']==(data['mode']=='normal')
    assert data.get('bundle_requested',False) is bundle
    if bundle:assert data['mode']=='normal'
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    frozen=json.loads((HERE/'rejections.json').read_text())
    cases=[(c,'$RUNS/output-'+c['id'],c['code']) for c in frozen['cases']]
    cases.extend((dict(id='existing-'+kind,entries=['square']),'$RUNS/existing-'+kind,'S_OUTPUT_EXISTS')
        for kind in frozen['existing_destinations'])
    prefix=(['$VIVE_ROOT/.venv/bin/python','$VIVE_ROOT/surface/tools/export_groups.py'] if data['mode']=='candidate'
        else ['$VIVE_ROOT/surface/vive','emit-core-exports'])
    commands={r['label']:r for r in data['commands']}
    assert len(commands)==len(data['commands'])==len(cases)==16
    wanted=[]
    for case,destination,code in cases:
        row=commands[case['id']]
        assert row['argv']==[*prefix,'$RUNS/input.vive',*(('--bundle',) if bundle else ()),'--output-dir',destination,
            *[v for e in case['entries'] for v in ('--entry',e)],*case.get('extra',[])]
        assert row['exit_code']==2 and not row['stdout'] and 'Traceback' not in row['stderr'] and 'outcome' not in row
        if code=='usage':assert 'usage:' in row['stderr']
        else:
            result=json.loads(row['stderr'])
            assert result['status']=='rejected-core-exports' and result['profile']=='scalar-0' and result['diagnostic']['code']==code
        wanted.append(dict(id=case['id'],source_unchanged=True,**(
            dict(existing_preserved=True) if case['id'].startswith('existing-') else dict(output_absent=True))))
    assert data['cases']==wanted
