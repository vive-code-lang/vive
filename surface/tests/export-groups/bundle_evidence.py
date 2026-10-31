"""Retain named-module composition, exact C, literals, privacy and wrong routing."""
import json
from pathlib import Path
import re

from .baseline import MODES
from .evidence import HERE,PREFIX,BIN,scenarios,validate_baseline


EMIT_CODE=('import json,sys;from surface.tools.export_groups import prepare,publish;'
    'print(json.dumps(publish(prepare(sys.argv[1],sys.argv[4:],calls=sys.argv[2],bundle=True),sys.argv[3])))')


def validate(data):
    _validate(data,flow=False)


def validate_flow(data):
    _validate(data,flow=True)


def _validate(data,*,flow):
    assert data['route']==('surface-bundle-flow-v1' if flow else 'named-multi-entry-control-v1') and data['status']=='passed'
    normal=flow and data.get('mode','candidate')=='normal'
    assert data['source_dirty'] is False and data['normal_bundle_admission'] is normal
    if flow:assert data.get('mode','candidate') in ('candidate','normal')
    assert data['freeze']=='b67fae5c' and data['privacy_freeze']=='57a20fc7'
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    baseline=json.loads((HERE.parents[2]/'docs/research/results/export-groups/single-baseline.json').read_text());validate_baseline(baseline)
    previous={r['subject']:r for r in baseline['subjects']}
    if flow:
        control=json.loads((HERE.parents[2]/'docs/research/results/export-groups/named-bundle-control.json').read_text())
        validate(control)
        assert data['control_source']==control['source_revision'] and data['exact_core']==18
        controls={r['group']:r for r in control['groups']}
    fixtures=scenarios();fixtures.insert(2,('privacy',PREFIX+'bundle-privacy.vive',json.loads((HERE/'bundle-privacy.json').read_text())['cases']))
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==(432 if flow else 448)
    for label,row in commands.items():
        assert 'outcome' not in row and '--trust-foreign-module' not in row['argv']
        if label.endswith(('-duplicate','-private')):
            assert row['exit_code']==1 and row['stderr']
            assert ('duplicate procedure' in row['stderr'] and 'bundle_entry_0' in row['stderr']) if label.endswith('-duplicate') else 'is private to its module' in row['stderr']
        else:assert row['exit_code']==0 and not row['stderr']
    wanted=set();groups=[];runs=[];refusals=[]
    for scenario,source,cases in fixtures:
        for calls in ('inline','shared'):
            label=scenario+'-'+calls;directory='$RUNS/'+label;module=directory+('/exports.vive' if flow else '/module.vive')
            wanted.update((label+'-admit',label+'-many',label+'-duplicate'))
            group=next(r for r in data['groups'] if r['group']==label);products=group['products']
            assert [p['entry'] for p in products]==list(dict.fromkeys(r['entry'] for r in cases))
            if flow:
                assert products==controls[label]['products']
                wanted.update((label+'-emit',label+'-inspect'))
                emit=commands[label+'-emit'];reply=group['reply'];manifest=group['manifest']
                if normal:
                    assert emit['argv']==['$VIVE_ROOT/surface/vive','emit-core-exports',source,'--bundle','--calls',calls,
                        '--output-dir',directory,*[v for p in products for v in ('--entry',p['entry'])]]
                else:
                    assert Path(emit['argv'][0]).name.startswith('python')
                    assert emit['argv'][1:]==['-c',EMIT_CODE,source,calls,directory,*[p['entry'] for p in products]]
                assert commands[label+'-inspect']['argv']==['$VIVE_ROOT/surface/vive','edit','inspect',source,'--entry',products[0]['entry']]
                assert reply==json.loads(emit['stdout']) and reply['output_dir']==directory and reply['manifest']=='manifest.json'
                assert reply['core_module']==manifest['core_module']=='exports.vive'
                assert reply['status']==manifest['status']=='emitted-core-exports'
                assert reply['profile']==manifest['profile']=='scalar-0' and manifest['schema_version']==1
                assert reply['core_admission']==manifest['core_admission']=='not-run' and manifest['calls']==calls
                assert reply['revision']==manifest['revision']==group['independent_revision']==json.loads(commands[label+'-inspect']['stdout'])['revision']
                assert manifest['source']==Path(source).name and reply['entries']==[p['entry'] for p in products]
                assert manifest['entries']==[dict(entry=p['entry'],core=p['core'],source_map=Path(p['core']).with_suffix('.map.json').name,
                    core_entry=p['root'],api=p['api']) for p in products]
            for index,product in enumerate(products):
                entry=product['entry'];prefix=label+'-'+entry;selected=[r for r in cases if r['entry']==entry]
                assert product['cases']==selected and product['root']=='bundle_entry_'+str(index) and product['symbol']=='vive_'+entry
                assert product['core']==str(index)+'-'+entry+'.vive' and product['outputs']==(2 if entry=='classify' else 1)
                assert product['api']['profile']=='scalar-0'
                if scenario!='privacy':assert product['api']==previous[prefix]['api']
                assert product['mappings']['source']==Path(source).name and product['mappings']['mappings']
                wanted.update(prefix+s for s in ('-separate','-reference'))
                if not flow:
                    wanted.update((prefix+'-api',prefix+'-emit'))
                    assert product['api']==json.loads(commands[prefix+'-api']['stdout'])
                    assert commands[prefix+'-api']['argv']==['$VIVE_ROOT/surface/vive','api',source,'--entry',entry]
                    assert commands[prefix+'-emit']['argv']==['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry',entry,
                        '--export-name',product['root'],'--calls',calls,'--output',directory+'/'+product['core'],'--map',directory+'/'+str(index)+'-'+entry+'.map.json']
                assert commands[prefix+'-separate']['argv']==[BIN+'nativeC','export',module,product['root'],product['symbol']]
                assert commands[prefix+'-separate']['stdout_bytes']>0
                assert commands[prefix+'-reference']['argv']==['$LAKE','env','lean','--run',PREFIX+'BundleReference.lean',module,
                    product['root'],*[str(r['input']) for r in selected]]
                assert [json.loads(l) for l in commands[prefix+'-reference']['stdout'].splitlines()]==[{k:r[k] for k in ('ok','words')} for r in selected]
            assert commands[label+'-admit']['argv']==[BIN+'vive','check',module]
            assert commands[label+'-many']['argv']==[BIN+'nativeC','export-many',module,directory+'/many',*[v for p in products for v in (p['root'],p['symbol'])]]
            assert commands[label+'-many']['stdout']==''
            for mode,flags in MODES.items():
                library=directory+'/libbundle-'+mode+'.so';wanted.add(label+'-'+mode+'-library')
                assert commands[label+'-'+mode+'-library']['argv']==['clang-18','-std=c11',*flags,'-fPIC','-shared','-I','$VIVE_ROOT/core/runtime',
                    *[directory+'/many/'+p['symbol']+'.c' for p in products],'-o',library]
                for product in products:
                    entry=product['entry'];prefix=label+'-'+entry+'-'+mode;binary=directory+'/'+entry+'-'+mode;wanted.add(prefix+'-observer')
                    assert commands[prefix+'-observer']['argv']==['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(product['outputs']),
                        '-Dvive_export='+product['symbol'],PREFIX+'observe.c',library,'-Wl,-rpath,'+directory,'-o',binary]
                    for row in product['cases']:
                        command=prefix+'-'+str(row['input']);wanted.add(command)
                        assert commands[command]['argv']==[binary,str(row['input'])]
                        observed=json.loads(commands[command]['stdout']);assert observed=={k:row[k] for k in ('ok','words')}
                        runs.append(dict(group=label,entry=entry,mode=mode,input=row['input'],observed=observed))
            assert group['scenario']==scenario and group['calls']==calls
            assert [l['mode'] for l in group['libraries']]==list(MODES) and all(l['bytes']>0 for l in group['libraries'])
            groups.append(group);refusals.append(dict(group=label,kind='duplicate-public-root',detected=True))
            assert commands[label+'-duplicate']['argv']==[BIN+'vive','check',directory+'/duplicate-root.vive']
            if scenario=='privacy' and calls=='shared':
                wanted.add(label+'-private');refusals.append(dict(group=label,kind='outside-private-helper',detected=True))
                assert commands[label+'-private']['argv']==[BIN+'vive','check',directory+'/outside-helper.vive']
    wanted.update(('wrong-root-admitted','wrong-root-build','wrong-root-observe'))
    assert commands['wrong-root-admitted']['argv']==[BIN+'nativeC','export-many',
        '$RUNS/plain-inline/'+('exports.vive' if flow else 'module.vive'),'$RUNS/wrong-root','bundle_entry_2','vive_square']
    observed=json.loads(commands['wrong-root-observe']['stdout'])
    assert commands['wrong-root-build']['argv']==['clang-18','-std=c11','-O2','-DOUTPUTS=1','-Dvive_export=vive_square',
        '-I','$VIVE_ROOT/core/runtime','$RUNS/wrong-root/vive_square.c',PREFIX+'observe.c','-o','$RUNS/wrong-root/observe']
    assert commands['wrong-root-observe']['argv']==['$RUNS/wrong-root/observe','3']
    assert data['mutation']==dict(kind='wrong-admitted-entry-binding',observed=observed,expected=dict(ok=True,words=[9]),detected=True)
    assert observed==dict(ok=True,words=[6])
    assert set(commands)==wanted and data['groups']==groups and data['runs']==runs and data['refusals']==refusals
    assert data['exact_c']==18 and data['reference_observations']==86 and data['native_observations']==258
