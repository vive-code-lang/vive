"""Retain and check every matched header treatment, refusal and cost sample."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import re
import statistics

from .check import MODES,SUBJECTS

HERE=Path(__file__).resolve().parent
AV1=HERE.parent
PREFIX='$VIVE_ROOT/'+str(HERE.relative_to(HERE.parents[5]))+'/'
AVPREFIX='$VIVE_ROOT/'+str(AV1.relative_to(HERE.parents[5]))+'/'


def expand(archived):
    data=deepcopy(archived)
    if 'format' not in data:return data
    assert data.pop('format')=='matched-header-cost-receipts-v1'
    pool=data.pop('stdout_pool')
    for row in data['commands']:
        if 'stdout_receipt' in row:
            index=row.pop('stdout_receipt');assert type(index) is int and 0<=index<len(pool)
            row['stdout']=pool[index]
    return data


def archive(data):
    validate(data)
    result=deepcopy(data);result['format']='matched-header-cost-receipts-v1'
    pool=result['stdout_pool']=[]
    for row in result['commands']:
        if 'stdout' in row:
            value=row.pop('stdout')
            if value not in pool:pool.append(value)
            row['stdout_receipt']=pool.index(value)
    assert expand(result)==data
    return result


def validate(archived):
    data=expand(archived)
    assert data['route']=='matched-av1-header-costs-v1' and data['status']=='passed'
    assert data['source_dirty'] is False and data['qualification_complete'] is True
    assert data['normal_admission'] is False and data['whole_agent_gate'] is False and data['application_comparison'] is False
    assert data['control_freeze']=='4725452c' and data['guard_freeze']=='2c047996'
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    commands={r['label']:r for r in data['commands']}
    assert len(commands)==len(data['commands'])==571
    for row in commands.values():
        assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
        assert row['elapsed_seconds']>0 and row['user_seconds']>=0 and row['system_seconds']>=0 and row['max_rss_kib']>0
        assert '--trust-foreign-module' not in row['argv'] and '-flto' not in row['argv']
    assert [r['subject'] for r in data['subjects']]==SUBJECTS
    bin='$VIVE_ROOT/core/.lake/build/bin/'
    provider='$VIVE_ROOT/ports/ffmpeg/av1_obu/header.vive'
    assert commands['declarations']['argv']==[bin+'declarations',provider]
    assert commands['guard-declarations']['argv']==[bin+'declarations',PREFIX+'domain-provider.vive']
    wanted={'compiler-version','size-version','strip-version','declarations','guard-declarations'}
    artifacts={(r['subject'],r['mode']):r for r in data['artifacts']}
    assert len(artifacts)==len(data['artifacts'])==21
    compiler={(r['subject'],r['iteration']):r for r in data['compiler_runs']}
    assert len(compiler)==len(data['compiler_runs'])==21
    runtime={(r['subject'],r['mode'],r['iteration']):r for r in data['runtime']}
    assert len(runtime)==len(data['runtime'])==126
    tape=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.tape')
    rows=tape.decode((AV1/'headers.bin').read_bytes())
    expected=sum(sum([1,*r['words']]) for r in rows if r['ok'])*1000 % (1<<64)
    for subject in SUBJECTS:
        for part in (subject,'guard-'+subject):
            suffixes=['-admit','-export']+([] if subject=='core' else ['-emit'])
            wanted.update(part+s for s in suffixes)
            program='$RUNS/'+part+'/program.vive'
            assert commands[part+'-admit']['argv']==[bin+'vive','check',program]
            assert commands[part+'-export']['argv']==[bin+'nativeC','export',program,'surface_export','vive_source']
            if subject!='core':
                storage,calls=subject.split('-');guard=part.startswith('guard-')
                assert commands[part+'-emit']['argv']==['$VIVE_ROOT/.venv/bin/python',AVPREFIX+'emit.py',PREFIX+'program.vive',
                    '--provider',PREFIX+'domain-provider.vive' if guard else provider,
                    '--interface','$RUNS/'+('guard-interface.json' if guard else 'interface.json'),
                    '--entry','header','--storage',storage,'--calls',calls,'--output',program]
                receipt=json.loads(commands[part+'-emit']['stdout'])
                assert receipt['normal_admission'] is False and receipt['source']==(HERE/'program.vive').read_text()
        wanted.add(subject+'-reference')
        assert json.loads(commands[subject+'-reference']['stdout'])==dict(cases=4381,accepted=4381,refused=0,unchanged_memory=4381,allocations=0)
        for mode,flags in MODES.items():
            prefix=subject+'-'+mode
            wanted.update(prefix+s for s in ('-object','-headers-link','-headers','-aliases-link','-aliases','-guard-build','-guards'))
            assert commands[prefix+'-headers']['stdout']=='4381 1574 2807\n'
            assert commands[prefix+'-aliases']['stdout']=='7\n'
            assert commands[prefix+'-guards']['stdout']=='6 domain/publication controls\n'
            for suffix in ('-object','-headers-link','-aliases-link','-guard-build'):
                argv=commands[prefix+suffix]['argv']
                assert argv[:2]==['clang-18','-std=c11'] and argv[4:4+len(flags)]==flags
            assert commands[prefix+'-guard-build']['argv'][-3]==PREFIX+'domains.c'
            if mode=='sanitized':continue
            wanted.update(prefix+s for s in ('-shared','-strip','-size'))
            entry=artifacts[subject,mode]
            assert all(entry[k]>0 for k in ('object_bytes','shared_bytes','executable_bytes','stripped_executable_bytes'))
            assert entry['stripped_executable_bytes']<=entry['executable_bytes']
            parsed=[dict(zip(('text','data','bss'),map(int,l.split()[:3]))) for l in commands[prefix+'-size']['stdout'].splitlines()[1:]]
            assert entry['sections']==dict(zip(('object','shared','executable','stripped'),parsed))
            if mode in ('O2','Oz'):
                wanted.add(prefix+'-bench-link')
                for iteration in range(9):
                    label='runtime-'+str(iteration)+'-'+mode+'-'+subject;wanted.add(label)
                    run=runtime[subject,mode,iteration]
                    assert run==dict(subject=subject,mode=mode,iteration=iteration,**json.loads(commands[label]['stdout']))
                    assert run['cases']==4381 and run['calls']==4381000 and run['nanoseconds']>0 and run['checksum']==expected
                    assert commands[label]['argv']==['$RUNS/'+subject+'/'+mode+'-bench',AVPREFIX+'headers.bin','1000']
        for iteration in range(3):
            prefix='compile-'+str(iteration)+'-'+subject
            suffixes=([] if subject=='core' else ['-query','-emit'])+['-admit','-export','-clang','-link']
            labels=[prefix+s for s in suffixes];wanted.update(labels)
            run=compiler[subject,iteration];assert run['commands']==labels
            for key in ('elapsed_seconds','user_seconds','system_seconds'):
                assert run[key]==sum(commands[label][key] for label in labels)
            assert run['peak_rss_kib']==max(commands[label]['max_rss_kib'] for label in labels)
        summary=data['summary'][subject]
        assert summary['compiler_median_seconds']==statistics.median(compiler[subject,i]['elapsed_seconds'] for i in range(3))
        assert summary['runtime_median_ns_per_call']=={m:statistics.median(runtime[subject,m,i]['nanoseconds']/4381000 for i in range(9)) for m in ('O2','Oz')}
    assert set(commands)==wanted
    assert data['reference_observations']==30667 and data['native_observations']==123032
    assert set(data['tokens'])=={'cl100k_base','o200k_base'}
    for token in data['tokens'].values():
        assert all(type(token[k]) is int and token[k]>0 for k in ('surface','core','common_provider'))
        assert token['client_ratio']==token['surface']/token['core']
        assert token['with_provider_ratio']==(token['surface']+token['common_provider'])/(token['core']+token['common_provider'])
        assert token['whole_agent_measured'] is False
