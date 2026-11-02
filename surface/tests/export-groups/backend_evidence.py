"""Retain every matched backend sample, ordinary ABI and complete output sizes."""
import json
import re
import statistics

from surface.tests.retained_evidence.core_source import declarations
from .bundle_evidence import validate_flow
from .evidence import HERE,PREFIX,BIN


def validate(data, *, qualification=None):
    assert data['route']=='matched-bundle-backend-costs-v1' and data['status']=='passed' and data['source_dirty'] is False
    assert data['freeze']=='ddc5fcd5'
    for field in ('whole_agent_gate','runtime_measurement','application_size_claim'):assert data[field] is False
    for field in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[field])
    assert data['machine']['pinned_cpu'] in data['machine']['available_affinity']
    prior = qualification if qualification is not None else json.loads(
        (HERE.parents[2] / 'docs/research/results/export-groups/bundle-normal.json').read_text())
    validate_flow(prior)
    assert prior['mode']=='normal' and data['qualification_source']==prior['source_revision']
    controls={r['group']:r for r in prior['groups']};qualified={r['label']:r for r in prior['commands']}
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==360
    for row in commands.values():
        assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
        assert row['elapsed_seconds']>0 and row['user_seconds']>=0 and row['system_seconds']>=0 and row['max_rss_kib']>0
        assert '--trust-foreign-module' not in row['argv'] and '-flto' not in row['argv']
    wanted=[];order=[];by_group={}
    for iteration in range(9):
        for family,source in [('plain',PREFIX+'program.vive'),('modules',PREFIX+'modules/entry.vive')]:
            for calls in ('inline','shared'):
                control=controls[family+'-'+calls];products=control['products'];entries=[p['entry'] for p in products]
                for variant in (('separate','bulk') if iteration%2==0 else ('bulk','separate')):
                    key=(iteration,family,calls,variant);order.append(key)
                    label=str(iteration)+'-'+family+'-'+calls+'-'+variant;directory='$RUNS/'+label;output=directory+'/products'
                    module=output+'/exports.vive';cdir=directory+'/c';labels=[label+'-emit',label+'-admit']
                    assert commands[label+'-emit']['argv']==['$VIVE_ROOT/surface/vive','emit-core-exports',source,'--bundle','--calls',calls,
                        '--output-dir',output,*[v for e in entries for v in ('--entry',e)]]
                    assert json.loads(commands[label+'-emit']['stdout'])=={**control['reply'],'output_dir':output}
                    assert commands[label+'-admit']['argv']==[BIN+'vive','check',module]
                    if variant=='bulk':
                        labels.append(label+'-export-many')
                        assert commands[labels[-1]]['argv']==[BIN+'nativeC','export-many',module,cdir,*[v for p in products for v in (p['root'],p['symbol'])]]
                        assert commands[labels[-1]]['stdout']==''
                    else:
                        for p in products:
                            command=label+'-'+p['entry']+'-export';labels.append(command)
                            assert commands[command]['argv']==[BIN+'nativeC','export',module,p['root'],p['symbol']]
                            assert commands[command]['stdout_bytes']==qualified[family+'-'+calls+'-'+p['entry']+'-separate']['stdout_bytes']
                    labels.append(label+'-clang')
                    assert commands[labels[-1]]['argv']==['clang-18','-std=c11','-O2','-fPIC','-shared','-I','$VIVE_ROOT/core/runtime',
                        *[cdir+'/'+p['symbol']+'.c' for p in products],'-o',directory+'/libbundle.so']
                    wanted.extend(labels);by_group[key]=labels
    assert list(commands)==wanted and [(r['iteration'],r['family'],r['calls'],r['variant']) for r in data['groups']]==order
    for row in data['groups']:
        key=row['iteration'],row['family'],row['calls'],row['variant'];labels=by_group[key]
        control=controls[row['family']+'-'+row['calls']];products=control['products']
        assert row['commands']==labels and row['exact_qualified_core_c'] is True
        assert row['command_elapsed_sum']==sum(commands[l]['elapsed_seconds'] for l in labels)
        assert row['group_wall_seconds']>=row['command_elapsed_sum']
        assert row['emission_seconds']==commands[labels[0]]['elapsed_seconds']
        assert row['export_seconds']==sum(commands[l]['elapsed_seconds'] for l in labels if l.endswith(('-export','-export-many')))
        for field in ('user_seconds','system_seconds'):assert row[field]==sum(commands[l][field] for l in labels)
        assert row['peak_rss_kib']==max(commands[l]['max_rss_kib'] for l in labels)
        expected={'manifest.json','exports.vive',*[name for p in control['manifest']['entries'] for name in (p['core'],p['source_map'])]}
        files={f['path']:f['bytes'] for f in row['emitted_files']}
        assert len(files)==len(row['emitted_files']) and set(files)==expected and all(v>0 for v in files.values())
        assert files['manifest.json']==len((json.dumps(control['manifest'],indent=2)+'\n').encode())
        imports = ''.join('import ' + p['core'] + '\n' for p in products)
        module_source = control.get('core_module_source', 'import storage\n' + imports)
        assert declarations(module_source) == imports
        assert files['exports.vive'] == len(module_source.encode())
        for p in products:assert files[p['core'].removesuffix('.vive')+'.map.json']==len((json.dumps(p['mappings'],indent=2)+'\n').encode())
        generated=[dict(path=p['symbol']+'.c',bytes=qualified[row['family']+'-'+row['calls']+'-'+p['entry']+'-separate']['stdout_bytes']) for p in products]
        assert row['generated_files']==sorted(generated,key=lambda r:r['path'])
        assert row['shared_bytes']==next(l['bytes'] for l in control['libraries'] if l['mode']=='O2')
    assert set(data['summary'])=={f+'-'+c for f in ('plain','modules') for c in ('inline','shared')}
    for family in ('plain','modules'):
        for calls in ('inline','shared'):
            rows=[r for r in data['groups'] if r['family']==family and r['calls']==calls];ratios=[];exports=[]
            for iteration in range(9):
                pair={r['variant']:r for r in rows if r['iteration']==iteration};a,b=pair['bulk'],pair['separate']
                for field in ('emitted_files','generated_files','shared_bytes'):assert a[field]==b[field]
                ratios.append(a['command_elapsed_sum']/b['command_elapsed_sum']);exports.append(a['export_seconds']/b['export_seconds'])
            assert data['summary'][family+'-'+calls]==dict(separate=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='separate'),
                bulk=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='bulk'),paired_ratios=ratios,
                median_paired_ratio=statistics.median(ratios),bulk_faster_pairs=sum(r<1 for r in ratios),
                export_ratios=exports,median_export_ratio=statistics.median(exports))
