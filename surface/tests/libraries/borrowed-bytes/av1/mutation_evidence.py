"""Preserve admitted byte mistakes and their unchanged independent expectations."""
from copy import deepcopy
import json
import re

from .baseline import MODES
from .evidence import BIN,HERE,PREFIX,PROVIDER
from .mutation_check import manifest
from .mutations import mutate
from .source_evidence import expand as expand_source


def expand(data):
    result=deepcopy(data)
    if 'format' not in result:return result
    assert result.pop('format')=='byte-mutation-receipts-v1'
    pools=result.pop('receipt_pools')
    def fetch(key,index):
        assert type(index) is int and 0<=index<len(pools[key])
        return deepcopy(pools[key][index])
    for row in result['commands']:
        if 'stdout_receipt' in row:row['stdout']=fetch('stdout',row.pop('stdout_receipt'))
    for rows,keys in [(result['surface'],('source','api','mappings')),
            (result['programs'],('original_core','mutated_core'))]:
        for row in rows:
            for key in keys:row[key]=fetch(key,row.pop(key+'_receipt'))
    return result


def archive(data):
    validate(data)
    result=deepcopy(data);result['format']='byte-mutation-receipts-v1'
    pools=result['receipt_pools']={key:[] for key in ('stdout','source','api','mappings','original_core','mutated_core')}
    def intern(key,value):
        if value not in pools[key]:pools[key].append(value)
        return pools[key].index(value)
    for row in result['commands']:
        if 'stdout' in row:row['stdout_receipt']=intern('stdout',row.pop('stdout'))
    for rows,keys in [(result['surface'],('source','api','mappings')),
            (result['programs'],('original_core','mutated_core'))]:
        for row in rows:
            for key in keys:row[key+'_receipt']=intern(key,row.pop(key))
    assert expand(result)==data
    return result


def validate(data):
    data=expand(data)
    assert data['status']=='passed' and data['source_dirty'] is False and data['normal_admission'] is False
    assert data['route']=='admitted-surface-byte-mutations-v1'
    assert data['oracle_freeze']=='65255482' and data['mutation_freeze']=='4edda195'
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
    wanted_commands=set()
    providers={'real':PROVIDER,'invalid-kind':PREFIX+'invalid-kind.vive'}
    for name,provider in providers.items():
        command=name+'-declarations';wanted_commands.add(command)
        assert commands[command]['argv']==[BIN+'declarations',provider]
        interface=json.loads(commands[command]['stdout'])
        proc=next(p for p in interface['procedures'] if p['name']=='av1_sized_obu_header')
        assert not any(proc[k] for k in ('params','keyParams','orderParams'))
        assert [(f['name'],f['ty'],f['entry'],f['ok'],f['err']) for f in proc['formals']]==[
            ('input',{'kind':'bytes'},True,True,True),
            *((n,{'kind':'word'},False,True,False) for n in ('span','payload','kind'))]
        assert all(not any(f.get(k) is not None for k in ('loanFrom','loanFromAny','pairedFrom')) for f in proc['formals'])
    surfaces={row['subject']:row for row in data['surface']}
    programs={row['subject']:row for row in data['programs']}
    assert len(surfaces)==len(data['surface']) and len(programs)==len(data['programs'])
    runs={}
    for row in data['runs']:
        key=(row['subject'],row['receiver'],row.get('mode'),row.get('placement'),row.get('case'))
        assert key not in runs
        runs[key]=row
    wanted_surfaces,wanted_programs,wanted_runs=set(),set(),set()
    cases=manifest()
    qualified=expand_source(json.loads((HERE.parents[4]/'docs/research/results/borrowed-byte-calls/surface-qualification.json').read_text()))
    apis={row['subject']:row['api'] for row in qualified['surface']}
    def execute(label,entry,selected,wrong):
        program='$RUNS/'+label+'/program.vive'
        assert commands[label+'-check']['argv']==[BIN+'vive','check',program]
        assert commands[label+'-reference']['argv']==['$LAKE','env','lean','--run',PREFIX+'Reference.lean',
            program,'surface_export','$RUNS/'+label+'/cases.json']
        assert commands[label+'-export']['argv']==[BIN+'nativeC','export',program,'surface_export','vive_mutant']
        assert commands[label+'-export']['stdout_bytes']>0
        wanted_commands.update(label+suffix for suffix in ('-check','-reference','-export'))
        outcomes=[case['wrong' if wrong else 'intended'] for case in selected]
        key=(label,'reference',None,None,None);wanted_runs.add(key)
        observed=dict(cases=len(selected),accepted=sum(c['ok'] for c in outcomes),refused=sum(not c['ok'] for c in outcomes),
            unchanged_memory=len(selected),allocations=0)
        assert runs[key]==dict(subject=label,receiver='reference',wrong=wrong,cases=[c['id'] for c in selected],observed=observed)
        assert json.loads(commands[label+'-reference']['stdout'])==observed
        for mode,flags in MODES.items():
            command=label+'-'+mode;binary='$RUNS/'+label+'/'+mode
            wanted_commands.add(command+'-build')
            assert commands[command+'-build']['argv']==['clang-18','-std=c11',*flags,
                '-DINPUT_WORDS='+str(2 if entry=='window' else 0),'-DOUTPUT_WORDS='+str(4 if entry=='window' else 2),
                '-I','$VIVE_ROOT/core/runtime','$RUNS/'+label+'/generated.c',PREFIX+'mutation-observer.c','-o',binary]
            for placement in ('left','right'):
                for case,outcome in zip(selected,outcomes):
                    name=command+'-'+placement+'-'+case['id'];wanted_commands.add(name)
                    words=case['inputs'] or [0,0]
                    assert commands[name]['argv']==[binary,case['hex'],*map(str,words),placement]
                    key=(label,'native',mode,placement,case['id']);wanted_runs.add(key)
                    assert runs[key]==dict(subject=label,receiver='native',wrong=wrong,mode=mode,placement=placement,
                        case=case['id'],observed=outcome,detected=wrong)
                    assert json.loads(commands[name]['stdout'])==outcome
    for storage in ('ordinary','temporary','lazy'):
        for strategy in ('inline','shared'):
            for provider,entry in [('real','window'),('invalid-kind','ignore')]:
                selected=[c for c in cases if c['provider']==provider]
                label='correct-'+storage+'-'+strategy+'-'+provider;wanted_surfaces.add(label)
                row=surfaces[label]
                assert row['provider']==provider and row['source']==(HERE/'program.vive').read_text()
                assert row['status']=='experimental-byte-view-emission' and row['normal_admission'] is False
                assert (row['entry'],row['storage'],row['calls'])==(entry,storage,strategy)
                assert row['outputs']==(4 if entry=='window' else 2) and row['mappings']
                assert row['api']==apis[storage+'-'+strategy+'-'+entry]
                command=label+'-emit';wanted_commands.add(command)
                assert commands[command]['argv'][1:]==[PREFIX+'emit.py',PREFIX+'program.vive',
                    '--provider',providers[provider],'--interface','$RUNS/'+provider+'-interface.json',
                    '--entry',entry,'--storage',storage,'--calls',strategy,'--output','$RUNS/'+label+'/program.vive']
                assert json.loads(commands[command]['stdout'])=={k:v for k,v in row.items() if k not in ('subject','provider')}
                execute(label,entry,selected,False)
                originals=[]
                for case in selected:
                    label='wrong-'+storage+'-'+strategy+'-'+case['id'];wanted_programs.add(label)
                    changed=programs[label]
                    assert changed['mutated_core']==mutate(changed['original_core'],case['id'])
                    assert (changed['provider'],changed['entry'],changed['storage'],changed['calls'],changed['mutation'])==(
                        provider,entry,storage,strategy,case['id'])
                    originals.append(changed['original_core'])
                    execute(label,entry,[case],True)
                assert all(text==originals[0] for text in originals)
    assert set(commands)==wanted_commands and set(runs)==wanted_runs
    assert set(surfaces)==wanted_surfaces and set(programs)==wanted_programs
    assert data['reference_observations']==72 and data['native_observations']==432 and data['admissions']==48
