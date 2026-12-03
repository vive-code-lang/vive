"""Keep the Core byte baseline distinct from a future Surface integration."""
import json
from pathlib import Path
import re

from .baseline import MODES
from .tape import decode, summary

HERE=Path(__file__).resolve().parent
PREFIX='$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/av1/'
PROVIDER='$VIVE_ROOT/ports/ffmpeg/av1_obu/header.vive'
BIN='$VIVE_ROOT/core/.lake/build/bin/'


def validate(data):
    # The archived baseline predates the dedicated fixture and provider field.
    provider=data.get('provider',PROVIDER)
    assert provider in (PROVIDER,PREFIX+'header.vive')
    assert data['status']=='passed' and data['source_dirty'] is False
    assert data['surface_admitted'] is False and data['oracle_freeze']=='65255482'
    assert data['route']=='av1-core-byte-baseline-v1'
    for key in ('source_revision','core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}',data[key])
    tape=decode((HERE/'headers.bin').read_bytes())
    assert data['tape']==summary(tape)==dict(cases=4381,unique_headers=1886,accepted=1574,
        refused=2807,accepted_span_beyond_input=1142)
    frozen=json.loads((HERE/'header-cases.json').read_text())
    counts={'original':(4381,1574,2807),'literals':(24,16,8),'windows':(12,7,5)}
    assert len(frozen['headers'])==24 and sum(c['ok'] for c in frozen['headers'])==16
    assert len(frozen['windows'])==12 and sum(not c.get('trap',False) for c in frozen['windows'])==7
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])
    for row in commands.values():
        assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
    assert commands['declarations']['argv']==[BIN+'declarations',provider]
    declared=json.loads(commands['declarations']['stdout'])
    proc=next(p for p in declared['procedures'] if p['name']=='av1_sized_obu_header')
    assert not any(proc[k] for k in ('params','keyParams','orderParams'))
    assert [(f['name'],f['ty'],f['entry'],f['ok'],f['err'],f['loanFrom']) for f in proc['formals']]==[
        ('input',{'kind':'bytes'},True,True,True,None),
        *((n,{'kind':'word'},False,True,False,None) for n in ('span','payload','kind'))]
    assert commands['window-admission']['argv']==[BIN+'vive','check',PREFIX+'window-control.vive']
    assert commands['export-header']['argv']==[BIN+'nativeC','export-many',provider,'$RUNS/portable',
        'av1_sized_obu_header','vive_av1_sized_obu_header','--value-root','vive_av1_sized_obu_header']
    assert commands['export-window']['argv']==[BIN+'nativeC','export',PREFIX+'window-control.vive','window','vive_window']
    assert commands['export-window']['stdout_bytes']>0
    wanted_commands={'compiler-version','declarations','window-admission','export-header','export-window'}
    runs={}
    for row in data['runs']:
        key=(row['receiver'],row['suite'],row.get('mode'),row.get('placement'),row.get('case'))
        assert key not in runs
        runs[key]=row
    wanted_runs=set()
    for suite,(total,yes,no) in counts.items():
        key=('reference',suite,None,None,None);wanted_runs.add(key)
        observed=dict(cases=total,accepted=yes,refused=no,unchanged_memory=total,allocations=0)
        command=suite+'-reference';wanted_commands.add(command)
        assert runs[key]['observed']==json.loads(commands[command]['stdout'])==observed
        source,entry=(PREFIX+'window-control.vive','window') if suite=='windows' else (provider,'av1_sized_obu_header')
        assert commands[command]['argv']==['$LAKE','env','lean','--run',PREFIX+'Reference.lean',source,entry,'$RUNS/'+suite+'.json']
    for mode,flags in MODES.items():
        for suite in ('original','literals'):
            command=mode+'-'+suite;wanted_commands.add(command)
            key=('native',suite,mode,None,None);wanted_runs.add(key)
            assert runs[key]['observed']==list(map(int,commands[command]['stdout'].split()))==list(counts[suite])
            assert commands[command]['argv']==['$RUNS/headers-'+mode,
                PREFIX+'headers.bin' if suite=='original' else '$RUNS/literals.bin']
        for kind in ('header','window'):
            command=mode+'-'+kind+'-build';wanted_commands.add(command)
            tail=(['-I','$RUNS/portable','$RUNS/portable/vive_av1_sized_obu_header.c',PREFIX+'headers.c','-o','$RUNS/headers-'+mode]
                if kind=='header' else ['$RUNS/window.c',PREFIX+'windows.c','-o','$RUNS/windows-'+mode])
            assert commands[command]['argv']==['clang-18','-std=c11',*flags,'-I','$VIVE_ROOT/core/runtime',*tail]
        for placement in ('left','right'):
            for case in frozen['windows']:
                command=mode+'-'+placement+'-'+case['id'];wanted_commands.add(command)
                key=('native','windows',mode,placement,case['id']);wanted_runs.add(key)
                assert commands[command]['argv']==['$RUNS/windows-'+mode,case['hex'],str(case['first']),str(case['end']),placement]
                wanted=dict(ok=not case.get('trap',False),words=case.get('words',[]))
                assert runs[key]['observed']==json.loads(commands[command]['stdout'])==wanted
    assert set(commands)==wanted_commands and set(runs)==wanted_runs
    assert data['reference_observations']==4417 and data['native_observations']==13287
