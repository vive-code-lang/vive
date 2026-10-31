"""Require every public pipeline sample, added metadata cost and exact artifact."""
import json
from pathlib import Path
import re
import statistics

from .evidence import validate_flow,expand_flow,HERE,PREFIX,BIN


def validate(data):
    assert data['route']=='public-export-workflow-costs-v1' and data['status']=='passed' and data['source_dirty'] is False
    assert data['freeze']=='62fbb837' and data['normal_group_admission'] is True and data['normal_byte_admission'] is False
    assert data['whole_agent_gate'] is False and data['equal_failure_contract'] is False
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    prior=expand_flow(json.loads((HERE.parents[2]/'docs/research/results/export-groups/composition-normal.json').read_text()))
    validate_flow(prior);assert data['qualification_source']==prior['source_revision']
    manifests={r['group']:r['manifest'] for r in prior['groups']}
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==560
    for row in commands.values():
        assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
        assert row['elapsed_seconds']>0 and row['user_seconds']>=0 and row['system_seconds']>=0 and row['max_rss_kib']>0
        assert '--trust-foreign-module' not in row['argv'] and '-flto' not in row['argv'] and row['stdout_bytes']>=0
    wanted=set();order=[];selected={}
    for iteration in range(5):
        for family,source in [('plain',PREFIX+'program.vive'),('modules',PREFIX+'modules/entry.vive')]:
            for calls in ('inline','shared'):
                contract=manifests[family+'-'+calls];entries=[p['entry'] for p in contract['entries']]
                for treatment in (('separate','group') if iteration%2==0 else ('group','separate')):
                    key=(iteration,family,calls,treatment);order.append(key)
                    label=str(iteration)+'-'+family+'-'+calls+'-'+treatment;directory='$RUNS/'+label+'/products';labels=[]
                    if treatment=='group':
                        command=label+'-emit';labels.append(command)
                        assert commands[command]['argv']==['$VIVE_ROOT/surface/vive','emit-core-exports',source,'--calls',calls,
                            '--output-dir',directory,*[v for e in entries for v in ('--entry',e)]]
                        reply=json.loads(commands[command]['stdout'])
                        assert reply==dict(status='emitted-core-exports',profile='scalar-0',output_dir=directory,manifest='manifest.json',
                            entries=entries,revision=contract['revision'],core_admission='not-run')
                    else:
                        for item in contract['entries']:
                            command=label+'-'+item['entry']+'-emit';labels.append(command)
                            assert commands[command]['argv']==['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry',item['entry'],
                                '--calls',calls,'--output',directory+'/'+item['core'],'--map',directory+'/'+item['source_map']]
                            assert commands[command]['stdout']=='' and commands[command]['stdout_bytes']==0
                    for item in contract['entries']:
                        entry=item['entry'];prefix=label+'-'+entry;program=directory+'/'+item['core'];labels.extend(prefix+s for s in ('-admit','-export','-clang','-link'))
                        assert commands[prefix+'-admit']['argv']==[BIN+'vive','check',program]
                        assert commands[prefix+'-export']['argv']==[BIN+'nativeC','export',program,'surface_export','vive_export']
                        assert commands[prefix+'-export']['exact_qualified_c'] is True and commands[prefix+'-export']['stdout_bytes']>0
                        flags=['clang-18','-std=c11','-O2','-fPIC','-I','$VIVE_ROOT/core/runtime']
                        assert commands[prefix+'-clang']['argv']==[*flags,'-c',directory+'/'+entry+'.c','-o',directory+'/'+entry+'.o']
                        assert commands[prefix+'-link']['argv']==[*flags,'-shared',directory+'/'+entry+'.o','-o',directory+'/'+entry+'.so']
                    selected[key]=labels;wanted.update(labels)
    assert set(commands)==wanted and [(r['iteration'],r['family'],r['calls'],r['treatment']) for r in data['groups']]==order
    for row in data['groups']:
        key=row['iteration'],row['family'],row['calls'],row['treatment'];labels=selected[key]
        assert row['commands']==labels and row['command_elapsed_sum']==sum(commands[l]['elapsed_seconds'] for l in labels)
        assert row['group_wall_seconds']>=row['command_elapsed_sum'] and row['emitted_file_bytes']>0
        assert row['peak_rss_kib']==max(commands[l]['max_rss_kib'] for l in labels)
        for field in ('user_seconds','system_seconds'):assert row[field]==sum(commands[l][field] for l in labels)
        assert [a['entry'] for a in row['artifacts']]==[p['entry'] for p in manifests[row['family']+'-'+row['calls']]['entries']]
        assert all(a['object_bytes']>0 and a['shared_bytes']>0 for a in row['artifacts'])
    for family in ('plain','modules'):
        for calls in ('inline','shared'):
            rows=[r for r in data['groups'] if r['family']==family and r['calls']==calls]
            for iteration in range(5):
                pair=[r for r in rows if r['iteration']==iteration];assert len(pair)==2 and pair[0]['artifacts']==pair[1]['artifacts']
                group=next(r for r in pair if r['treatment']=='group');separate=next(r for r in pair if r['treatment']=='separate')
                assert group['emitted_file_bytes']>separate['emitted_file_bytes']
            medians={t:statistics.median(r['command_elapsed_sum'] for r in rows if r['treatment']==t) for t in ('separate','group')}
            assert data['summary'][family+'-'+calls]==dict(**medians,group_to_separate_ratio=medians['group']/medians['separate'])
    assert set(data['token_templates'])=={'cl100k_base','o200k_base'}
    import tiktoken
    for name,counts in data['token_templates'].items():
        encoder=tiktoken.get_encoding(name);expected={}
        for row in data['groups']:
            if row['iteration']:continue
            key=row['family']+'-'+row['calls']+'-'+row['treatment']
            expected[key]=sum(len(encoder.encode(json.dumps(commands[l]['argv'],separators=(',',':'))))+len(encoder.encode(commands[l].get('stdout','')))
                for l in row['commands'] if l.endswith('-emit'))
        assert counts==expected
