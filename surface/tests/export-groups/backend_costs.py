#!/usr/bin/env python3
"""Measure separate/bulk Core exports with the same public Source bundle."""
import argparse
import importlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT))
measurement=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.measurement')
evidence=importlib.import_module('surface.tests.export-groups.bundle_evidence')
backend_evidence=importlib.import_module('surface.tests.export-groups.backend_evidence')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--qualified-artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    qualified=args.qualified_artifacts.resolve();prior=json.loads((qualified/'report.json').read_text());evidence.validate_flow(prior)
    assert prior['mode']=='normal' and prior['normal_bundle_admission'] is True
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    affinity=sorted(os.sched_getaffinity(0));cpu=affinity[0];os.sched_setaffinity(0,{cpu})
    data=dict(status='running',route='matched-bundle-backend-costs-v1',source_revision=pin,core_tools_built_from=built,
        source_dirty=False,freeze='ddc5fcd5',qualification_source=prior['source_revision'],commands=[],groups=[],summary={},
        whole_agent_gate=False,runtime_measurement=False,application_size_claim=False,
        machine=dict(platform=platform.platform(),python=platform.python_version(),available_affinity=affinity,pinned_cpu=cpu))
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(label,argv,*,emission=False):
        usage,stdout,stderr=measurement.measured(argv,out/('command-'+str(len(data['commands']))),cwd=ROOT)
        row=dict(label=label,argv=[norm(s) for s in argv],**usage,stderr=norm(stderr))
        row.update(stdout_bytes=len(stdout.encode())) if emission else row.update(stdout=norm(stdout))
        data['commands'].append(row);save();assert usage['exit_code']==0 and 'outcome' not in usage and not stderr,(label,stdout,stderr)
        return stdout
    controls={r['group']:r for r in prior['groups']};core=ROOT/'core';native=core/'.lake/build/bin/nativeC'
    save()
    try:
        for iteration in range(9):
            for family,source in [('plain',HERE/'program.vive'),('modules',HERE/'modules/entry.vive')]:
                for calls in ('inline','shared'):
                    control=controls[family+'-'+calls];contract=control['manifest'];entries=[p['entry'] for p in control['products']]
                    for variant in (('separate','bulk') if iteration%2==0 else ('bulk','separate')):
                        label=str(iteration)+'-'+family+'-'+calls+'-'+variant;directory=out/label;directory.mkdir()
                        products=directory/'products';first=len(data['commands']);started=time.perf_counter()
                        reply=json.loads(run(label+'-emit',[ROOT/'surface/vive','emit-core-exports',source,'--bundle','--calls',calls,
                            '--output-dir',products,*[v for e in entries for v in ('--entry',e)]]))
                        assert json.loads((products/'manifest.json').read_text())==contract
                        assert reply=={**control['reply'],'output_dir':str(products)}
                        inventory=[]
                        for path in sorted(products.iterdir()):
                            assert path.read_bytes()==(qualified/(family+'-'+calls)/path.name).read_bytes()
                            inventory.append(dict(path=path.name,bytes=path.stat().st_size))
                        assert {r['path'] for r in inventory}=={'manifest.json','exports.vive',*[n for p in contract['entries'] for n in (p['core'],p['source_map'])]}
                        module=products/contract['core_module'];run(label+'-admit',[core/'.lake/build/bin/vive','check',module])
                        cdir=directory/'c';pairs=[v for p in control['products'] for v in (p['root'],p['symbol'])]
                        if variant=='bulk':assert not run(label+'-export-many',[native,'export-many',module,cdir,*pairs])
                        else:
                            cdir.mkdir()
                            for product in control['products']:
                                text=run(label+'-'+product['entry']+'-export',[native,'export',module,product['root'],product['symbol']],emission=True)
                                (cdir/(product['symbol']+'.c')).write_text(text)
                        generated=[]
                        for path in sorted(cdir.iterdir()):
                            assert path.read_bytes()==(qualified/(family+'-'+calls)/'many'/path.name).read_bytes()
                            generated.append(dict(path=path.name,bytes=path.stat().st_size))
                        assert {r['path'] for r in generated}=={p['symbol']+'.c' for p in control['products']}
                        library=directory/'libbundle.so'
                        run(label+'-clang',['clang-18','-std=c11','-O2','-fPIC','-shared','-I',core/'runtime',
                            *[cdir/(p['symbol']+'.c') for p in control['products']],'-o',library])
                        expected=next(r['bytes'] for r in control['libraries'] if r['mode']=='O2')
                        assert library.stat().st_size==expected
                        wall=time.perf_counter()-started;commands=data['commands'][first:]
                        data['groups'].append(dict(iteration=iteration,family=family,calls=calls,variant=variant,
                            commands=[r['label'] for r in commands],emitted_files=inventory,generated_files=generated,
                            shared_bytes=library.stat().st_size,exact_qualified_core_c=True,group_wall_seconds=wall,
                            command_elapsed_sum=sum(r['elapsed_seconds'] for r in commands),
                            export_seconds=sum(r['elapsed_seconds'] for r in commands if r['label'].endswith(('-export','-export-many'))),
                            emission_seconds=commands[0]['elapsed_seconds'],user_seconds=sum(r['user_seconds'] for r in commands),
                            system_seconds=sum(r['system_seconds'] for r in commands),peak_rss_kib=max(r['max_rss_kib'] for r in commands)))
                        save()
        for family in ('plain','modules'):
            for calls in ('inline','shared'):
                rows=[r for r in data['groups'] if r['family']==family and r['calls']==calls];ratios=[];exports=[]
                for iteration in range(9):
                    pair={r['variant']:r for r in rows if r['iteration']==iteration};a,b=pair['bulk'],pair['separate']
                    for key in ('emitted_files','generated_files','shared_bytes'):assert a[key]==b[key]
                    ratios.append(a['command_elapsed_sum']/b['command_elapsed_sum']);exports.append(a['export_seconds']/b['export_seconds'])
                data['summary'][family+'-'+calls]=dict(separate=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='separate'),
                    bulk=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='bulk'),paired_ratios=ratios,
                    median_paired_ratio=statistics.median(ratios),bulk_faster_pairs=sum(r<1 for r in ratios),
                    export_ratios=exports,median_export_ratio=statistics.median(exports))
        assert len(data['groups'])==72 and len(data['commands'])==360
        data['status']='passed'
        backend_evidence.validate(data, qualification=prior)
        save()
        print(json.dumps(data['summary'], indent=2))
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
