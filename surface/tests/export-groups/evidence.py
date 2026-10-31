"""Validate the unchanged single-export baseline against frozen literal cases."""
import json
from pathlib import Path
import re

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
