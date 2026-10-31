"""Require every real group member, original contract, admission and observer."""
import importlib
import json
from pathlib import Path
import re

from .check import ENTRIES,MODES

ROOT=Path(__file__).resolve().parents[6]
PREFIX='$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/av1/'
BIN='$VIVE_ROOT/core/.lake/build/bin/'
PROVIDER='$VIVE_ROOT/ports/ffmpeg/av1_obu/header.vive'


def validate(data):
    assert data['route']=='internal-bounded-export-groups-v1' and data['status']=='passed'
    assert data['source_dirty'] is False and data['normal_admission'] is False and data['whole_agent_gate'] is False
    assert data['freeze']=='d89d1579' and data['previous_runtime_reexecuted'] is False
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.source_evidence')
    old=evidence.expand(json.loads((ROOT/'docs/research/results/borrowed-byte-calls/surface-qualification.json').read_text()))
    evidence.validate(old);previous={r['subject']:r for r in old['surface']}
    assert data['previous_source']==old['source_revision']
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==135
    old_commands={r['label']:r for r in old['commands']}
    for label,row in commands.items():
        assert 'outcome' not in row and '--trust-foreign-module' not in row['argv']
        if label in ('unknown-last','existing-output'):
            assert row['exit_code']==2 and not row['stdout']
            refusal=json.loads(row['stderr']);assert refusal['status']=='rejected-export-batch'
            assert refusal['normal_admission'] is False and refusal['diagnostic']['code']=='S_BATCH'
        else:assert row['exit_code']==0 and not row['stderr']
    assert commands['declarations']['argv']==[BIN+'declarations',PROVIDER]
    assert json.loads(commands['declarations']['stdout'])==json.loads(old_commands['declarations']['stdout'])
    wanted={'declarations','unknown-last','existing-output'};subjects=[]
    for storage in ('ordinary','temporary','lazy'):
        for calls in ('inline','shared'):
            label=storage+'-'+calls;directory='$RUNS/'+label;wanted.add(label+'-group')
            group=json.loads(commands[label+'-group']['stdout'])
            assert group['status']=='experimental-export-batch' and group['normal_admission'] is False
            assert [r['entry'] for r in group['entries']]==ENTRIES
            argv=['$VIVE_ROOT/.venv/bin/python',PREFIX+'batch/emit.py',PREFIX+'program.vive','--provider',PROVIDER,
                '--interface','$RUNS/interface.json','--storage',storage,'--calls',calls,'--output-dir',directory+'/group']
            assert commands[label+'-group']['argv']==argv+[v for e in ENTRIES for v in ('--entry',e)]
            for entry,receipt in zip(ENTRIES,group['entries']):
                subject=label+'-'+entry;wanted.update(subject+s for s in ('-separate','-admit','-export'))
                expected={k:v for k,v in previous[subject].items() if k!='subject'}
                assert receipt==expected==json.loads(commands[subject+'-separate']['stdout'])
                assert commands[subject+'-separate']['argv']==['$VIVE_ROOT/.venv/bin/python',PREFIX+'emit.py',
                    PREFIX+'program.vive','--provider',PROVIDER,'--interface','$RUNS/interface.json',
                    '--entry',entry,'--storage',storage,'--calls',calls,'--output',directory+'/separate/'+entry+'.vive']
                program=directory+'/group/'+entry+'.vive';symbol='vive_window' if entry=='window' else 'vive_source'
                assert commands[subject+'-admit']['argv']==[BIN+'vive','check',program]
                assert commands[subject+'-export']['argv']==[BIN+'nativeC','export',program,'surface_export',symbol]
                assert commands[subject+'-export']['stdout_bytes']==old_commands[subject+'-export']['stdout_bytes']
                subjects.append(dict(subject=subject,exact_source_api_maps=True,exact_rebased_core=True,admitted=True,exact_c=True))
            for mode,flags in MODES.items():
                key=label+'-'+mode;wanted.update((key+'-build',key));binary=directory+'/group/'+mode
                assert commands[key+'-build']['argv']==['clang-18','-std=c11',*flags,'-DOUTPUTS=4',
                    '-I','$VIVE_ROOT/core/runtime',directory+'/group/header.c',PREFIX+'source-headers.c','-o',binary]
                assert commands[key]['argv']==[binary,PREFIX+'headers.bin'] and commands[key]['stdout']=='4381 1574 2807\n'
    assert set(commands)==wanted and data['subjects']==subjects
    assert all(data[k]==30 for k in ('exact_source_api_maps','exact_core','admissions','exact_c'))
    assert data['native_observations']==78858
