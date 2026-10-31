"""Check all paired pipeline commands, shared receipts and unfavorable samples."""
from copy import deepcopy
import json
from pathlib import Path
import re
import statistics

from .check import ENTRIES
from .evidence import validate as validate_qualification,ROOT,PREFIX,BIN,PROVIDER


def qualification():
    data=json.loads((ROOT/'docs/research/results/borrowed-byte-calls/export-batch-qualification.json').read_text())
    validate_qualification(data);return data


def expand(archived):
    data=deepcopy(archived)
    if 'format' not in data:return data
    assert data.pop('format')=='export-group-cost-stdout-refs-v1'
    assert data.pop('receipt_base')=='export-batch-qualification.json'
    old={r['label']:r for r in qualification()['commands']}
    for row in data['commands']:
        if 'stdout_reference' in row:
            assert 'stdout' not in row
            label=row.pop('stdout_reference');assert label in old and 'stdout' in old[label]
            row['stdout']=old[label]['stdout']
    return data


def validate(archived):
    data=expand(archived);prior=qualification();old={r['label']:r for r in prior['commands']}
    assert data['route']=='internal-export-group-costs-v1' and data['status']=='passed'
    assert data['source_dirty'] is False and data['normal_admission'] is False and data['whole_agent_gate'] is False
    assert data['freeze']=='d89d1579' and data['qualification_source']==prior['source_revision']
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==864
    for row in commands.values():
        assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
        assert row['elapsed_seconds']>0 and row['user_seconds']>=0 and row['system_seconds']>=0 and row['max_rss_kib']>0
        assert '--trust-foreign-module' not in row['argv'] and '-flto' not in row['argv']
    wanted=set();order=[];groups={}
    for iteration in range(3):
        for storage in ('ordinary','temporary','lazy'):
            for calls in ('inline','shared'):
                form=storage+'-'+calls
                for treatment in (('separate','group') if iteration%2==0 else ('group','separate')):
                    key=(iteration,form,treatment);order.append(key)
                    label=str(iteration)+'-'+form+'-'+treatment;directory='$RUNS/'+label;products=directory+'/products'
                    labels=[label+'-query'];query=commands[labels[0]]
                    assert query['argv']==[BIN+'declarations',PROVIDER] and query['stdout']==old['declarations']['stdout']
                    if treatment=='group':
                        command=label+'-emit';labels.append(command)
                        assert commands[command]['argv']==['$VIVE_ROOT/.venv/bin/python',PREFIX+'batch/emit.py',PREFIX+'program.vive',
                            '--provider',PROVIDER,'--interface',directory+'/interface.json','--storage',storage,'--calls',calls,
                            '--output-dir',products,*[v for e in ENTRIES for v in ('--entry',e)]]
                        assert commands[command]['stdout']==old[form+'-group']['stdout']
                    else:
                        for entry in ENTRIES:
                            command=label+'-'+entry+'-emit';labels.append(command)
                            assert commands[command]['argv']==['$VIVE_ROOT/.venv/bin/python',PREFIX+'emit.py',PREFIX+'program.vive',
                                '--provider',PROVIDER,'--interface',directory+'/interface.json','--entry',entry,
                                '--storage',storage,'--calls',calls,'--output',products+'/'+entry+'.vive']
                            assert commands[command]['stdout']==old[form+'-'+entry+'-separate']['stdout']
                    for entry in ENTRIES:
                        prefix=label+'-'+entry;program=products+'/'+entry+'.vive';symbol='vive_window' if entry=='window' else 'vive_source'
                        labels.extend(prefix+s for s in ('-admit','-export','-clang','-link'))
                        assert commands[prefix+'-admit']['argv']==[BIN+'vive','check',program]
                        assert commands[prefix+'-export']['argv']==[BIN+'nativeC','export',program,'surface_export',symbol]
                        assert commands[prefix+'-export']['exact_qualified_c'] is True
                        assert commands[prefix+'-export']['stdout_bytes']==old[form+'-'+entry+'-export']['stdout_bytes']
                        flags=['clang-18','-std=c11','-O2','-fPIC','-I','$VIVE_ROOT/core/runtime']
                        assert commands[prefix+'-clang']['argv']==[*flags,'-c',products+'/'+entry+'.c','-o',products+'/'+entry+'.o']
                        assert commands[prefix+'-link']['argv']==[*flags,'-shared',products+'/'+entry+'.o','-o',products+'/'+entry+'.so']
                    groups[key]=labels;wanted.update(labels)
    assert set(commands)==wanted
    assert [(r['iteration'],r['form'],r['treatment']) for r in data['groups']]==order
    for row in data['groups']:
        key=row['iteration'],row['form'],row['treatment'];labels=groups[key]
        assert row['commands']==labels
        assert row['command_elapsed_sum']==sum(commands[l]['elapsed_seconds'] for l in labels)
        assert row['group_wall_seconds']>=row['command_elapsed_sum']
        for field in ('user_seconds','system_seconds'):assert row[field]==sum(commands[l][field] for l in labels)
        assert row['peak_rss_kib']==max(commands[l]['max_rss_kib'] for l in labels)
        assert [a['entry'] for a in row['artifacts']]==ENTRIES
        assert all(a['object_bytes']>0 and a['shared_bytes']>0 for a in row['artifacts'])
    for form in (s+'-'+c for s in ('ordinary','temporary','lazy') for c in ('inline','shared')):
        rows=[r for r in data['groups'] if r['form']==form]
        for iteration in range(3):
            pair=[r for r in rows if r['iteration']==iteration];assert len(pair)==2 and pair[0]['artifacts']==pair[1]['artifacts']
        medians={t:statistics.median(r['command_elapsed_sum'] for r in rows if r['treatment']==t) for t in ('separate','group')}
        assert data['summary'][form]==dict(**medians,group_to_separate_ratio=medians['group']/medians['separate'])
