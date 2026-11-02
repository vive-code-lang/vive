"""Lossless receipts checked against frozen literals, not compiler answers."""
from surface.tests.retained_evidence.core_source import declarations
from copy import deepcopy
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
FIELDS={'commands':('stdout',),'providers':('program','interface'),'surface':('source','api','mappings'),
    'subjects':('cases','program'),'runs':('observed',)}
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':[
    '-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
BASE='$VIVE_ROOT/surface/tests/libraries/multi-output'
CORE='$VIVE_ROOT/core/.lake/build/bin/'
COMPATIBILITY=[
    ('bool-B-separate-err','manual'),
    ('bool-BNB-shared-ok','lazy-shared-ignore'),
    ('zero-empty-both-ok-err','manual'),
    ('zero-empty-both-err-ok','lazy-shared-run'),
    ('zero-invalid-err-err','ordinary-inline-ignore'),
    ('zero-mixed-err-err','temporary-shared-run')]



def expand(data):
    if 'format' not in data:return deepcopy(data)
    result=deepcopy(data);assert result.pop('format')=='word-edge-bounded32-receipts-v1'
    pools=result.pop('receipt_pools')
    for section,names in FIELDS.items():
        for row in result[section]:
            for name in names:
                if name+'_receipt' in row:
                    index=row.pop(name+'_receipt');assert type(index) is int and 0<=index<len(pools[name])
                    row[name]=deepcopy(pools[name][index])
    return result


def archive(data):
    validate(data)
    result=deepcopy(data);result['format']='word-edge-bounded32-receipts-v1'
    result['receipt_pools']=pools={name:[] for names in FIELDS.values() for name in names}
    keys={name:{} for name in pools}
    for section,names in FIELDS.items():
        for row in result[section]:
            for name in names:
                if name in row:
                    value=row.pop(name);key=json.dumps(value,sort_keys=True,separators=(',',':'))
                    if key not in keys[name]:keys[name][key]=len(pools[name]);pools[name].append(value)
                    row[name+'_receipt']=keys[name][key]
    assert expand(result)==data
    return result


def write_archive(path,data):
    """Standard JSON with one receipt/pool value per line, preserving content."""
    encoded=archive(data);lines=['{']
    for index,(name,value) in enumerate(encoded.items()):
        prefix='  '+json.dumps(name)+': '
        if isinstance(value,list):
            lines.append(prefix+'[')
            lines.extend('    '+json.dumps(row,separators=(',',':'))+(',' if i+1<len(value) else '') for i,row in enumerate(value))
            lines.append('  ]'+(',' if index+1<len(encoded) else ''))
        elif name=='receipt_pools':
            lines.append(prefix+'{')
            for j,(key,pool) in enumerate(value.items()):
                lines.append('    '+json.dumps(key)+': [')
                lines.extend('      '+json.dumps(row,separators=(',',':'))+(',' if i+1<len(pool) else '') for i,row in enumerate(pool))
                lines.append('    ]'+(',' if j+1<len(value) else ''))
            lines.append('  }'+(',' if index+1<len(encoded) else ''))
        else:lines.append(prefix+json.dumps(value)+(',' if index+1<len(encoded) else ''))
    lines.append('}');path.write_text('\n'.join(lines)+'\n')
    assert expand(json.loads(path.read_text()))==data


def answer(case):
    return dict(inputs=case['inputs'],ok=not case.get('trap',False),words=case.get('words',[]),fault=None)


def validate(data):
    from importlib import import_module
    factory=import_module('surface.tests.libraries.multi-output.edge-values.sources')
    data=expand(data)
    assert data['status']=='passed' and data['route']=='internal-word-edge-bounded32-v1'
    assert data['source_dirty'] is False and data['normal_admission'] is False and data['oracle_freeze']=='04cf8ada' and data['profile_freeze']=='a34cc032'
    for name in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[name])
    corpus=json.loads((HERE/'cases.json').read_text())
    profile=json.loads((HERE/'bounded32.json').read_text())
    assert profile['word_domain']==[0,2**32-1]
    for key in ('selected_original_literals','deferred_original_literals','additional_literals'):
        assert data[key]==profile[key]
    selections={row['family']:row for row in profile['families']}
    for family in corpus['families']:
        selected=selections[family['id']];original={c['id']:c for c in family['cases']}
        family['cases']=[original[k] for k in selected['selected_case_ids']]+selected['additional_literals']
    families={f['id']:f for f in corpus['families']}
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==8479
    used=set()
    def command(label,argv=None,code=0):
        used.add(label);row=commands[label];assert row['exit_code']==code and 'outcome' not in row
        assert not (row['stderr'] if code==0 else row['stdout'])
        if argv is not None:assert row['argv']==argv,(label,row['argv'],argv)
        return row
    command('compiler-version',['clang-18','--version'])
    command('lean-version',['$LAKE','env','lean','--version'])
    for name in families:
        directory='$RUNS/'+name;provider=directory+'/provider.vive';source=directory+'/source.vive'
        command(name+'-provider-check',[CORE+'vive','check',provider])
        declaration=json.loads(command(name+'-declarations',[CORE+'declarations',provider])['stdout'])
        assert any(p['name']=='deliver' for p in declaration['procedures'])
        common=['--core-library',provider,'--core-query','compiled','--lake','$LAKE']
        for action in ('check','inline','shared'):
            if action=='check':argv=['$VIVE_ROOT/surface/vive','check',source,*common]
            else:
                product=directory+'/normal-'+action+'.vive';mapping=product.removesuffix('.vive')+'.map.json'
                argv=['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry','run','--calls',action,
                    '--output',product,'--map',mapping,*common]
            row=command(name+'-normal-'+action,argv,2)
            assert json.loads(row['stderr'])['diagnostic']['code']=='S_LIBRARY' and 'Traceback' not in row['stderr']
    providers={row['family']:row for row in data['providers']}
    assert len(providers)==len(data['providers'])==70 and set(providers)==set(families)
    for name,row in providers.items():
        assert declarations(row['program'])==factory.provider(families[name])
        assert row['interface']==json.loads(commands[name+'-declarations']['stdout'])
    subjects={s['subject']:s for s in data['subjects']};assert len(subjects)==len(data['subjects'])==910
    wanted=set();source_apis={};ignore_apis=[]
    for name,family in families.items():
        for storage in ('ordinary','temporary','lazy'):
            for calls in ('inline','shared'):
                for entry in ('run','ignore'):wanted.add('-'.join((name,storage,calls,entry)))
        wanted.add(name+'-manual')
    assert set(subjects)==wanted
    for name,subject in subjects.items():
        family=families[subject['family']];storage=subject['storage'];calls=subject['calls'];entry=subject['entry']
        assert subject['cases']==[c for c in family['cases'] if c['entry']==entry]
        manual=storage=='manual'
        if manual:assert calls=='core' and entry=='run' and name==family['id']+'-manual'
        else:
            assert storage in ('ordinary','temporary','lazy') and calls in ('inline','shared') and entry in ('run','ignore')
            assert name=='-'.join((family['id'],storage,calls,entry))
        expected_path='$RUNS/'+family['id']+'/'+('manual' if manual else '-'.join((storage,calls,entry)))+'/program.vive'
        assert subject['path']==expected_path and subject['procedure']==('observe' if manual else 'surface_export')
        assert subject['width']==(family['width'] if entry=='run' else 1)
        assert subject['inputs']==(3 if family['kind']=='dynamic' else 0)
        assert isinstance(subject['program'],str) and subject['program']
        if manual:assert subject['program']==factory.manual(family,'../provider.vive')
        header=next(line for line in subject['program'].splitlines() if line.startswith('proc '+subject['procedure']+' '))
        assert len(re.findall(r'\b\w+:word\b',header.split(' ok ',1)[0]))==subject['inputs']
        assert len(re.findall(r'\b\w+\?:word\b',header.split(' ok ',1)[0]))==subject['width']
        command(name+'-check',[CORE+'vive','check',expected_path])
        directory=expected_path.removesuffix('/program.vive')
        command(name+'-export',[CORE+'nativeC','export',expected_path,subject['procedure'],'vive_arity'])
        tape=''.join(' '.join(map(str,c['inputs']))+'\n' for c in subject['cases'])
        for mode,flags in MODES.items():
            binary=directory+'/'+mode
            command(name+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(subject['width']),'-DINPUTS='+str(subject['inputs']),
                '-I','$VIVE_ROOT/core/runtime',directory+'/generated.c',BASE+'/edge-values/observer.c','-o',binary])
            row=command(name+'-'+mode,[binary,'--batch']);assert row['stdin']==tape
            assert [json.loads(line) for line in row['stdout'].splitlines()]==[answer(c) for c in subject['cases']]
    captured=set()
    for row in data['surface']:
        name=row['subject'];assert name not in captured;captured.add(name);subject=subjects[name];family=families[row['family']]
        assert subject['storage']!='manual' and row['entry']==subject['entry'] and row['calls']==subject['calls']
        directory='$RUNS/'+family['id'];source=directory+'/source.vive';program=subject['path']
        emitted=command(name+'-emit',['$VIVE_ROOT/.venv/bin/python',BASE+'/emit.py',source,'--provider',directory+'/provider.vive',
            '--interface',directory+'/interface.json','--entry',row['entry'],'--calls',row['calls'],
            '--storage',row['storage'],'--output',program])
        reply=json.loads(emitted['stdout'])
        assert {k:v for k,v in row.items() if k not in ('subject','family','calls','entry')}==reply
        assert row['source']==factory.source(family) and row['status']=='experimental-structured-word-emission'
        assert row['public_admission'] is False and row['inputs']==subject['inputs'] and row['outputs']==subject['width']
        assert row['storage']==subject['storage'] and row['mappings']
        for mapping in row['mappings']:
            assert 0<mapping['line']<=len(row['source'].splitlines())
            assert 0<mapping['core_line']<=len(subject['program'].splitlines())
            assert 0<mapping['column']<=len(row['source'].splitlines()[mapping['line']-1])
        api=row['api'];entry=row['entry'];assert api['profile']=='scalar-0' and api['module']=='word_edge_candidate'
        dynamic=family['kind']=='dynamic'
        parameters=[['raw','Word'],['mode','Bool'],['which','Which']] if dynamic else []
        assert api['functions']=={entry:dict(parameters=parameters,result='Answer' if entry=='run' else 'Word')}
        assert re.fullmatch('[0-9a-f]{64}',api['fingerprint'])
        domains={'Word':[0,2**32-1],'Which':[0,2]} if dynamic else {}
        if entry=='run':
            alternatives=[]
            for variant in family['order']:
                kinds=family['good' if variant=='Ok' else 'bad']
                fields=[factory.domain(k,i,variant) for i,k in enumerate(kinds)]
                alternatives.append([variant,fields])
                for i,(field,kind) in enumerate(zip(fields,kinds)):
                    if kind!='B':domains[field]=list(factory.bounds(kind,i,variant))
            assert api['sums']=={'Answer':alternatives}
            key=dynamic,tuple(family['good']),tuple(family['bad']),tuple(family['order'])
            if key in source_apis:assert source_apis[key]==api
            source_apis[key]=api
        else:
            domains['Word']=[0,2**32-1]
            assert 'sums' not in api;ignore_apis.append((dynamic,api))
        assert api['domains']==domains
    assert captured=={name for name,s in subjects.items() if s['storage']!='manual'} and len(captured)==840
    for dynamic in (True,False):
        apis=[api for kind,api in ignore_apis if kind==dynamic]
        assert apis and all(api==apis[0] for api in apis)
    for dynamic,good,bad,order in source_apis:
        if order==('Err','Ok'):
            assert source_apis[dynamic,good,bad,order]['fingerprint']!=source_apis[dynamic,good,bad,('Ok','Err')]['fingerprint']
    reference=command('reference-matrix',['$LAKE','env','lean','--run','$VIVE_ROOT/surface/tests/cross_layer/WordArityReference.lean','$RUNS/reference.json'])
    ref_rows=[json.loads(line) for line in reference['stdout'].splitlines()]
    assert [r['subject'] for r in ref_rows]==list(subjects)
    for row in ref_rows:assert row['observed']==[answer(c) for c in subjects[row['subject']]['cases']]
    comparisons=0
    for family,suffix in COMPATIBILITY:
        name=family+'-'+suffix;subject=subjects[name]
        row=command(name+'-reference-compatibility',['$LAKE','env','lean','--run','$VIVE_ROOT/surface/tests/results/Reference.lean',
            subject['path'],subject['procedure'],*(','.join(map(str,c['inputs'])) if c['inputs'] else '-' for c in subject['cases'])])
        assert [json.loads(line) for line in row['stdout'].splitlines()]==[answer(c) for c in subject['cases']]
        comparisons+=len(subject['cases'])
    seen=set();counts=dict(reference=0,native=0)
    for row in data['runs']:
        name=row['subject'];subject=subjects[name];receiver=row['receiver'];mode=row.get('mode','reference')
        assert (name,receiver,mode) not in seen;seen.add((name,receiver,mode))
        assert receiver in ('reference','native') and (mode=='reference' if receiver=='reference' else mode in MODES)
        assert row['observed']==[answer(c) for c in subject['cases']];counts[receiver]+=len(row['observed'])
    assert seen=={(name,receiver,mode) for name in subjects for receiver,modes in [('reference',['reference']),('native',MODES)] for mode in modes}
    assert data['reference_observations']==counts['reference']==17290 and data['native_observations']==counts['native']==51870
    assert data['reference_compatibility_observations']==comparisons and comparisons>0
    assert data['normal_refusals']==210 and data['core_admissions']==980 and set(commands)==used


def validate_observer(data):
    assert data['status']=='passed' and data['route']=='word-edge-native-observer-controls-v1'
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    assert data['builds']==8 and data['checks']==32
    commands={c['label']:c for c in data['commands']}
    assert len(commands)==len(data['commands'])==40
    subjects={s['subject']:s for s in data['subjects']}
    assert len(subjects)==len(data['subjects'])==8
    used=set()
    def command(label,argv,code=0,tape=None):
        used.add(label);row=commands[label]
        assert row['argv']==argv and row['exit_code']==code
        assert row['stdout']==row['stderr']==''
        assert row.get('stdin')==tape
    for inputs in (0,3):
        for outputs in range(1,5):
            name=f'in{inputs}-out{outputs}';row=subjects[name]
            assert row['inputs']==inputs and row['outputs']==outputs
            params=[*(f'uint64_t in{i}' for i in range(inputs)),*(f'uint64_t *out{i}' for i in range(outputs))]
            assert row['source']=='#include <stdint.h>\n#include <stdbool.h>\nbool vive_arity('+','.join(params)+'){*out0=0;return false;}\n'
            binary='$RUNS/'+name
            command(name+'-build',['clang-18','-O2','-DINPUTS='+str(inputs),'-DOUTPUTS='+str(outputs),
                binary+'.c',BASE+'/edge-values/observer.c','-o',binary])
            command(name+'-publication',[binary,*(['0','1','2'] if inputs else [])],4)
            command(name+'-batch-publication',[binary,'--batch'],4,'0 1 2\n' if inputs else '\n')
            command(name+'-wrong-arity',[binary] if inputs else [binary,'0'],2)
            command(name+'-malformed-batch',[binary,'--batch'],3,'0 1\n' if inputs else '0\n')
    assert set(commands)==used
