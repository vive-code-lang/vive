"""Complete internal Surface byte receipts, separate from the Core-only baseline."""
from copy import deepcopy
import hashlib
import json
import re

from .baseline import MODES
from .evidence import BIN, HERE, PREFIX, PROVIDER


def expand(data):
    result=deepcopy(data)
    if 'format' not in result:return result
    assert result.pop('format')=='surface-byte-receipts-v1'
    pools=result.pop('receipt_pools')
    def fetch(key,index):
        assert type(index) is int and 0<=index<len(pools[key])
        return deepcopy(pools[key][index])
    for row in result['commands']:
        if 'stdout_receipt' in row:row['stdout']=fetch('stdout',row.pop('stdout_receipt'))
    for row in result['surface']:
        for key in ('source','api','mappings'):row[key]=fetch(key,row.pop(key+'_receipt'))
    return result


def archive(data):
    validate(data)
    result=deepcopy(data);result['format']='surface-byte-receipts-v1'
    pools=result['receipt_pools']={key:[] for key in ('stdout','source','api','mappings')}
    def intern(key,value):
        if value not in pools[key]:pools[key].append(value)
        return pools[key].index(value)
    for row in result['commands']:
        if 'stdout' in row:row['stdout_receipt']=intern('stdout',row.pop('stdout'))
    for row in result['surface']:
        for key in ('source','api','mappings'):row[key+'_receipt']=intern(key,row.pop(key))
    assert expand(result)==data
    return result


def validate(data):
    data=expand(data)
    assert data['status']=='passed' and data['source_dirty'] is False and data['normal_admission'] is False
    assert data['route']=='internal-surface-byte-calls-v1' and data['oracle_freeze']=='65255482'
    for key in ('source_revision','core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}',data[key])
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])
    for label,row in commands.items():
        assert 'outcome' not in row
        if label in ('normal-closed','normal-root-closed'):
            assert row['exit_code']==2 and not row['stdout']
            assert json.loads(row['stderr'])['diagnostic']['code']==('S_SYNTAX' if label=='normal-closed' else 'S_RESOURCE')
        else:assert row['exit_code']==0 and not row['stderr']
    assert commands['declarations']['argv']==[BIN+'declarations',PROVIDER]
    interface=json.loads(commands['declarations']['stdout'])
    proc=next(p for p in interface['procedures'] if p['name']=='av1_sized_obu_header')
    assert not any(proc[k] for k in ('params','keyParams','orderParams'))
    assert [(f['name'],f['ty'],f['entry'],f['ok'],f['err']) for f in proc['formals']]==[
        ('input',{'kind':'bytes'},True,True,True),
        *((n,{'kind':'word'},False,True,False) for n in ('span','payload','kind'))]
    assert all(not any(f.get(k) is not None for k in ('loanFrom','loanFromAny','pairedFrom')) for f in proc['formals'])
    for label,path in [('normal-closed',PREFIX+'program.vive'),('normal-root-closed','$RUNS/normal-root.vive')]:
        assert commands[label]['argv']==['$VIVE_ROOT/surface/vive','check',path,'--core-library',PROVIDER,
            '--core-query','compiled','--lake','$LAKE']
    emissions={row['subject']:row for row in data['surface']}
    assert len(emissions)==len(data['surface'])
    runs={}
    for row in data['runs']:
        key=(row['subject'],row['receiver'],row.get('mode'),row.get('suite'),row.get('placement'),row.get('case'))
        assert key not in runs
        runs[key]=row
    wanted_subjects,wanted_runs=set(),set()
    wanted_commands={'compiler-version','declarations','normal-closed','normal-root-closed'}
    source=(HERE/'program.vive').read_text()
    windows=json.loads((HERE/'header-cases.json').read_text())['windows']
    for storage in ('ordinary','temporary','lazy'):
        for strategy in ('inline','shared'):
            for entry in ('header','via','window','ignore','repeated'):
                label=storage+'-'+strategy+'-'+entry;wanted_subjects.add(label)
                emission=emissions[label];program='$RUNS/'+label+'/program.vive'
                assert emission['status']=='experimental-byte-view-emission' and emission['normal_admission'] is False
                assert emission['source']==source
                assert (emission['storage'],emission['calls'],emission['entry'])==(storage,strategy,entry)
                width=2 if entry=='ignore' else 4
                assert emission['outputs']==width and emission['mappings']
                for mapping in emission['mappings']:
                    assert 0<mapping['line']<=len(source.splitlines()) and mapping['column']>0 and mapping['core_line']>0
                api=deepcopy(emission['api']);fingerprint=api.pop('fingerprint')
                assert fingerprint==hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':')).encode()).hexdigest()
                assert api['profile']=='scalar-0-internal-byte-views' and api['module']=='borrowed_header_candidate'
                signature=api['functions'][entry]
                assert signature['access']=={'input':'view'}
                assert signature['parameters']==[['input','Bytes']]+([['first','Index'],['last','Index']] if entry=='window' else [])
                assert signature['result']==({'Result':['Span','Code']} if entry=='ignore' else 'Header')
                if entry!='ignore':assert api['sums']['Header']==[['Err',[]],['Ok',['Span','Payload','Kind']]]
                assert commands[label+'-emit']['argv'][1:]==[PREFIX+'emit.py',PREFIX+'program.vive','--provider',PROVIDER,
                    '--interface','$RUNS/interface.json','--entry',entry,'--storage',storage,'--calls',strategy,'--output',program]
                assert json.loads(commands[label+'-emit']['stdout'])=={k:v for k,v in emission.items() if k!='subject'}
                assert commands[label+'-check']['argv']==[BIN+'vive','check',program]
                assert commands[label+'-reference']['argv']==['$LAKE','env','lean','--run',PREFIX+'Reference.lean',program,'surface_export','$RUNS/'+label+'/cases.json']
                key=(label,'reference',None,None,None,None);wanted_runs.add(key)
                total=4405 if entry=='header' else 12 if entry=='window' else 24
                no=5 if entry=='window' else 0
                observed=dict(cases=total,accepted=total-no,refused=no,unchanged_memory=total,allocations=0)
                assert runs[key]['observed']==json.loads(commands[label+'-reference']['stdout'])==observed
                symbol='vive_window' if entry=='window' else 'vive_source'
                assert commands[label+'-export']['argv']==[BIN+'nativeC','export',program,'surface_export',symbol]
                assert commands[label+'-export']['stdout_bytes']>0
                wanted_commands.update(label+suffix for suffix in ('-emit','-check','-reference','-export'))
                for mode,flags in MODES.items():
                    binary='$RUNS/'+label+'/'+mode
                    build=label+'-'+mode+'-build';wanted_commands.add(build)
                    observer='windows.c' if entry=='window' else 'source-headers.c'
                    assert commands[build]['argv']==['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(width),'-I',
                        '$VIVE_ROOT/core/runtime','$RUNS/'+label+'/generated.c',PREFIX+observer,'-o',binary]
                    if entry=='window':
                        for placement in ('left','right'):
                            for case in windows:
                                command=label+'-'+mode+'-'+placement+'-'+case['id'];wanted_commands.add(command)
                                key=(label,'native',mode,None,placement,case['id']);wanted_runs.add(key)
                                assert commands[command]['argv']==[binary,case['hex'],str(case['first']),str(case['end']),placement]
                                wanted=dict(ok=not case.get('trap',False),words=case.get('words',[]))
                                assert runs[key]['observed']==json.loads(commands[command]['stdout'])==wanted
                    else:
                        for suite in (('original','literals') if entry=='header' else ('literals',)):
                            command=label+'-'+mode+'-'+suite;wanted_commands.add(command)
                            key=(label,'native',mode,suite,None,None);wanted_runs.add(key)
                            assert commands[command]['argv']==[binary,PREFIX+'headers.bin' if suite=='original' else '$RUNS/literals.bin']
                            wanted=[4381,1574,2807] if suite=='original' else [24,16,8]
                            assert runs[key]['observed']==list(map(int,commands[command]['stdout'].split()))==wanted
    assert set(emissions)==wanted_subjects and set(runs)==wanted_runs and set(commands)==wanted_commands
    assert data['reference_observations']==26934 and data['native_observations']==81018


def validate_aliases(data):
    from .aliases import CONTROLS
    assert data['status']=='passed' and data['source_dirty'] is False and data['normal_admission'] is False
    assert data['route']=='surface-byte-host-publication-v1'
    for key in ('source_revision','core_tools_built_from','qualified_source'):
        assert re.fullmatch('[0-9a-f]{40}',data[key])
    prior=expand(json.loads((HERE.parents[4]/'docs/research/results/borrowed-byte-calls/surface-qualification.json').read_text()))
    validate(prior)
    assert data['qualified_source']==prior['source_revision'] and data['core_tools_built_from']==prior['core_tools_built_from']
    assert data['controls']==CONTROLS and len(CONTROLS)==7
    old={row['label']:row for row in prior['commands']}
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
    runs={(row['subject'],row['mode']):row for row in data['runs']}
    assert len(runs)==len(data['runs'])
    wanted_commands,wanted_runs=set(),set()
    for storage in ('ordinary','temporary','lazy'):
        for strategy in ('inline','shared'):
            label=storage+'-'+strategy+'-header'
            command=label+'-export';wanted_commands.add(command)
            assert commands[command]['argv']==[BIN+'nativeC','export','$QUALIFIED/'+label+'/program.vive','surface_export','vive_source']
            assert commands[command]['stdout_bytes']==old[command]['stdout_bytes'] and commands[command]['exact_qualified_c'] is True
            for mode,flags in MODES.items():
                key=(label,mode);wanted_runs.add(key)
                assert runs[key]==dict(subject=label,mode=mode,controls=7,passed=True)
                command=label+'-'+mode;wanted_commands.update((command,command+'-build'))
                binary='$RUNS/'+command
                assert commands[command+'-build']['argv']==['clang-18','-std=c11',*flags,'-I','$VIVE_ROOT/core/runtime',
                    '$QUALIFIED/'+label+'/generated.c',PREFIX+'aliases.c','-o',binary]
                assert commands[command]['argv']==[binary] and commands[command]['stdout']=='7\n'
    assert set(commands)==wanted_commands and set(runs)==wanted_runs and data['native_observations']==126


def expand_reconciliation(data):
    if 'format' not in data:return deepcopy(data)
    assert data['format']=='word-byte-reconciliation-delta-v1'
    assert data['base']=='issued-reconciliation.json'
    assert set(data['changes'])=={'source_revision','core_tools_built_from'}
    base=json.loads((HERE.parents[4]/'docs/research/results/borrowed-byte-calls'/data['base']).read_text())
    assert 'format' not in base
    return {**base,**data['changes']}


def validate_reconciliation(data):
    data=expand_reconciliation(data)
    import importlib
    word=importlib.import_module('surface.tests.libraries.multi-output.evidence')
    assert data['status']=='passed' and data['source_dirty'] is False and data['runtime_reexecuted'] is False
    assert data['route']=='word-byte-source-core-reconciliation-v1'
    for key in ('source_revision','core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}',data[key])
    root=HERE.parents[4]
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
    wanted,priors=set(),[]
    for kind,path,expander,validator in [('word','structured-word-calls/qualification.json',word.expand,word.validate),
            ('byte','borrowed-byte-calls/surface-qualification.json',expand,validate)]:
        prior=expander(json.loads((root/'docs/research/results'/path).read_text()));validator(prior)
        priors.append(dict(kind=kind,source=prior['source_revision'],core_tools=prior['core_tools_built_from']))
        old={row['label']:row for row in prior['commands']}
        command=kind+'-declarations';wanted.add(command)
        assert commands[command]['argv']==old['declarations']['argv']
        assert json.loads(commands[command]['stdout'])==json.loads(old['declarations']['stdout'])
        for row in prior['surface']:
            label=row['subject'];prefix=kind+'-'+label
            emitted=commands[prefix+'-emit'];wanted.update(prefix+suffix for suffix in ('-emit','-check','-export'))
            argv=old[label+'-emit']['argv'].copy()
            argv[argv.index('--interface')+1]='$RUNS/'+kind+'-interface.json'
            argv[argv.index('--output')+1]='$RUNS/'+prefix+'/program.vive'
            assert emitted['argv']==argv and emitted['exact_qualified_core'] is True
            assert json.loads(emitted['stdout'])=={k:v for k,v in row.items() if k!='subject'}
            assert commands[prefix+'-check']['argv']==[BIN+'vive','check','$RUNS/'+prefix+'/program.vive']
            assert commands[prefix+'-check']['stdout']==old[label+'-check']['stdout']
            exported=commands[prefix+'-export']
            argv=old[label+'-export']['argv'].copy();argv[2]='$RUNS/'+prefix+'/program.vive'
            assert exported['argv']==argv and exported['exact_qualified_c'] is True
            assert exported['stdout_bytes']==old[label+'-export']['stdout_bytes']
    assert set(commands)==wanted and data['prior']==priors
    assert all(data[k]==66 for k in ('emissions','admissions','exact_core','exact_c')) and data['declarations']==2
