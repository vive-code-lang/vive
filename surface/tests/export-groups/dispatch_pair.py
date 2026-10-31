#!/usr/bin/env python3
"""Alternate exact production source snapshots to isolate dispatch startup."""
import argparse
import importlib
import io
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tarfile
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT))
measurement=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.measurement')
evidence=importlib.import_module('surface.tests.export-groups.evidence')
SCOPES=['surface/compiler','surface/tools','surface/vive']
REVISIONS={'before':'90874081','after':'e30e2448'}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--qualified-artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    qualified=args.qualified_artifacts.resolve();prior=json.loads((qualified/'report.json').read_text());evidence.validate_flow(prior)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core',*SCOPES,str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    revisions={k:subprocess.check_output(['git','rev-parse',v],cwd=ROOT,text=True).strip() for k,v in REVISIONS.items()}
    changed=subprocess.check_output(['git','diff','--name-only',*revisions.values(),'--',*SCOPES],cwd=ROOT,text=True).splitlines()
    assert changed==['surface/compiler/cli.py']
    affinity=sorted(os.sched_getaffinity(0));cpu=affinity[0];os.sched_setaffinity(0,{cpu})
    data=dict(status='running',route='paired-export-dispatch-v1',source_revision=pin,core_tools_built_from=built,
        source_dirty=False,freeze='aaac8ef2',snapshots=revisions,changed_paths=changed,qualification_source=prior['source_revision'],
        commands=[],groups=[],summary={},snapshot_files=[],whole_agent_gate=False,
        scope='Controlled ignored production snapshots; same group publication/metadata and actual prebuilt backends. Not the live-checkout public timing run.',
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
    save()
    try:
        contents={}
        for variant,revision in revisions.items():
            directory=out/variant;directory.mkdir();contents[variant]={}
            archive=subprocess.check_output(['git','archive',revision,*SCOPES],cwd=ROOT)
            with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
                for item in tar:
                    path=directory/item.name
                    assert path.resolve().is_relative_to(directory)
                    if item.isdir():path.mkdir(parents=True,exist_ok=True);continue
                    assert item.isfile();body=tar.extractfile(item).read();path.parent.mkdir(parents=True,exist_ok=True)
                    path.write_bytes(body);path.chmod(item.mode&0o777);contents[variant][item.name]=body
        assert contents['before'].keys()==contents['after'].keys()
        assert [p for p in contents['before'] if contents['before'][p]!=contents['after'][p]]==changed
        data['snapshot_files']=list(contents['before']);save()
        manifests={r['group']:r['manifest'] for r in prior['groups']};core=ROOT/'core'
        for iteration in range(9):
            for family,source in [('plain',HERE/'program.vive'),('modules',HERE/'modules/entry.vive')]:
                for calls in ('inline','shared'):
                    contract=manifests[family+'-'+calls];entries=[p['entry'] for p in contract['entries']]
                    for variant in (('before','after') if iteration%2==0 else ('after','before')):
                        label=str(iteration)+'-'+family+'-'+calls+'-'+variant;directory=out/label;directory.mkdir()
                        products=directory/'products';first=len(data['commands']);started=time.perf_counter()
                        run(label+'-emit',[out/variant/'surface/vive','emit-core-exports',source,'--calls',calls,
                            '--output-dir',products,*[v for e in entries for v in ('--entry',e)]])
                        assert json.loads((products/'manifest.json').read_text())==contract
                        artifacts=[]
                        for item in contract['entries']:
                            entry=item['entry'];prefix=label+'-'+entry;program=products/item['core']
                            assert program.read_bytes()==(qualified/(family+'-'+calls)/item['core']).read_bytes()
                            assert (products/item['source_map']).read_bytes()==(qualified/(family+'-'+calls)/item['source_map']).read_bytes()
                            run(prefix+'-admit',[core/'.lake/build/bin/vive','check',program])
                            c=products/(entry+'.c');text=run(prefix+'-export',[core/'.lake/build/bin/nativeC','export',program,'surface_export','vive_export'],emission=True)
                            assert text.encode()==(qualified/(family+'-'+calls)/(entry+'.c')).read_bytes();c.write_text(text)
                            data['commands'][-1]['exact_qualified_c']=True
                            flags=['clang-18','-std=c11','-O2','-fPIC','-I',core/'runtime'];obj=products/(entry+'.o');shared=products/(entry+'.so')
                            run(prefix+'-clang',[*flags,'-c',c,'-o',obj]);run(prefix+'-link',[*flags,'-shared',obj,'-o',shared])
                            artifacts.append(dict(entry=entry,object_bytes=obj.stat().st_size,shared_bytes=shared.stat().st_size))
                        wall=time.perf_counter()-started;commands=data['commands'][first:]
                        data['groups'].append(dict(iteration=iteration,family=family,calls=calls,variant=variant,commands=[r['label'] for r in commands],
                            artifacts=artifacts,group_wall_seconds=wall,command_elapsed_sum=sum(r['elapsed_seconds'] for r in commands),
                            emission_seconds=commands[0]['elapsed_seconds'],user_seconds=sum(r['user_seconds'] for r in commands),
                            system_seconds=sum(r['system_seconds'] for r in commands),peak_rss_kib=max(r['max_rss_kib'] for r in commands)))
                        save()
        for family in ('plain','modules'):
            for calls in ('inline','shared'):
                rows=[r for r in data['groups'] if r['family']==family and r['calls']==calls];ratios=[];emissions=[]
                for iteration in range(9):
                    pair={r['variant']:r for r in rows if r['iteration']==iteration};a,b=pair['after'],pair['before']
                    assert a['artifacts']==b['artifacts'];ratios.append(a['command_elapsed_sum']/b['command_elapsed_sum']);emissions.append(a['emission_seconds']/b['emission_seconds'])
                data['summary'][family+'-'+calls]=dict(before=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='before'),
                    after=statistics.median(r['command_elapsed_sum'] for r in rows if r['variant']=='after'),paired_ratios=ratios,
                    median_paired_ratio=statistics.median(ratios),after_faster_pairs=sum(r<1 for r in ratios),
                    emission_ratios=emissions,median_emission_ratio=statistics.median(emissions))
        assert len(data['groups'])==72 and len(data['commands'])==936
        data['status']='passed';save();print(json.dumps(data['summary'],indent=2))
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
