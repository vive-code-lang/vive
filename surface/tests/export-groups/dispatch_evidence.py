"""Validate the paired snapshot experiment without upgrading its evidence scope."""
import json
from pathlib import Path
import re
import statistics

from .evidence import HERE,PREFIX,BIN,expand_flow,validate_flow


def validate(data):
    assert data['route']=='paired-export-dispatch-v1' and data['status']=='passed' and data['source_dirty'] is False
    assert data['freeze']=='aaac8ef2' and data['whole_agent_gate'] is False
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    assert set(data['snapshots'])=={'before','after'}
    assert data['snapshots']['before'].startswith('90874081') and data['snapshots']['after'].startswith('e30e2448')
    assert all(re.fullmatch('[0-9a-f]{40}',v) for v in data['snapshots'].values())
    assert data['changed_paths']==['surface/compiler/cli.py']
    files=data['snapshot_files'];assert len(files)==len(set(files))==34 and 'surface/vive' in files
    assert all(f=='surface/vive' or f.startswith(('surface/compiler/','surface/tools/')) for f in files)
    assert data['machine']['pinned_cpu'] in data['machine']['available_affinity']
    prior=expand_flow(json.loads((HERE.parents[2]/'docs/research/results/export-groups/composition-normal.json').read_text()))
    validate_flow(prior);assert data['qualification_source']==prior['source_revision']
    manifests={r['group']:r['manifest'] for r in prior['groups']}
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==936
    for row in commands.values():
        assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
        assert row['elapsed_seconds']>0 and row['user_seconds']>=0 and row['system_seconds']>=0 and row['max_rss_kib']>0
        assert '--trust-foreign-module' not in row['argv'] and '-flto' not in row['argv']
    wanted=set();order=[];labels_by_group={}
    for iteration in range(9):
        for family,source in [('plain',PREFIX+'program.vive'),('modules',PREFIX+'modules/entry.vive')]:
            for calls in ('inline','shared'):
                contract=manifests[family+'-'+calls];entries=[p['entry'] for p in contract['entries']]
                for variant in (('before','after') if iteration%2==0 else ('after','before')):
                    key=(iteration,family,calls,variant);order.append(key)
                    label=str(iteration)+'-'+family+'-'+calls+'-'+variant;directory='$RUNS/'+label+'/products';labels=[label+'-emit']
                    assert commands[labels[0]]['argv']==['$RUNS/'+variant+'/surface/vive','emit-core-exports',source,
                        '--calls',calls,'--output-dir',directory,*[v for e in entries for v in ('--entry',e)]]
                    assert json.loads(commands[labels[0]]['stdout'])==dict(status='emitted-core-exports',profile='scalar-0',
                        output_dir=directory,manifest='manifest.json',entries=entries,revision=contract['revision'],core_admission='not-run')
                    for item in contract['entries']:
                        entry=item['entry'];prefix=label+'-'+entry;labels.extend(prefix+s for s in ('-admit','-export','-clang','-link'))
                        assert commands[prefix+'-admit']['argv']==[BIN+'vive','check',directory+'/'+item['core']]
                        assert commands[prefix+'-export']['argv']==[BIN+'nativeC','export',directory+'/'+item['core'],'surface_export','vive_export']
                        assert commands[prefix+'-export']['exact_qualified_c'] is True and commands[prefix+'-export']['stdout_bytes']>0
                        flags=['clang-18','-std=c11','-O2','-fPIC','-I','$VIVE_ROOT/core/runtime']
                        assert commands[prefix+'-clang']['argv']==[*flags,'-c',directory+'/'+entry+'.c','-o',directory+'/'+entry+'.o']
                        assert commands[prefix+'-link']['argv']==[*flags,'-shared',directory+'/'+entry+'.o','-o',directory+'/'+entry+'.so']
                    wanted.update(labels);labels_by_group[key]=labels
    assert set(commands)==wanted and [(r['iteration'],r['family'],r['calls'],r['variant']) for r in data['groups']]==order
    for row in data['groups']:
        key=row['iteration'],row['family'],row['calls'],row['variant'];labels=labels_by_group[key]
        assert row['commands']==labels and row['command_elapsed_sum']==sum(commands[l]['elapsed_seconds'] for l in labels)
        assert row['emission_seconds']==commands[labels[0]]['elapsed_seconds'] and row['group_wall_seconds']>=row['command_elapsed_sum']
        for field in ('user_seconds','system_seconds'):assert row[field]==sum(commands[l][field] for l in labels)
        assert row['peak_rss_kib']==max(commands[l]['max_rss_kib'] for l in labels)
        assert [a['entry'] for a in row['artifacts']]==[p['entry'] for p in manifests[row['family']+'-'+row['calls']]['entries']]
        assert all(a['object_bytes']>0 and a['shared_bytes']>0 for a in row['artifacts'])
    for family in ('plain','modules'):
        for calls in ('inline','shared'):
            rows=[r for r in data['groups'] if r['family']==family and r['calls']==calls];ratios=[];emissions=[]
            for iteration in range(9):
                pair={r['variant']:r for r in rows if r['iteration']==iteration};a,b=pair['after'],pair['before']
                assert a['artifacts']==b['artifacts'];ratios.append(a['command_elapsed_sum']/b['command_elapsed_sum']);emissions.append(a['emission_seconds']/b['emission_seconds'])
            assert data['summary'][family+'-'+calls]==dict(before=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='before'),
                after=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='after'),paired_ratios=ratios,
                median_paired_ratio=statistics.median(ratios),after_faster_pairs=sum(r<1 for r in ratios),
                emission_ratios=emissions,median_emission_ratio=statistics.median(emissions))
