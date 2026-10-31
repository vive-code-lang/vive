#!/usr/bin/env python3
"""Measure real public single/group workflows, including group metadata costs."""
import argparse
import importlib
import importlib.metadata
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
evidence=importlib.import_module('surface.tests.export-groups.evidence')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--qualified-artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    qualified=args.qualified_artifacts.resolve();prior=json.loads((qualified/'report.json').read_text());evidence.validate_flow(prior)
    assert prior['mode']=='normal'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='public-export-workflow-costs-v1',source_revision=pin,core_tools_built_from=built,
        source_dirty=False,freeze='62fbb837',qualification_source=prior['source_revision'],
        normal_group_admission=True,normal_byte_admission=False,whole_agent_gate=False,equal_failure_contract=False,
        commands=[],groups=[],summary={},token_templates={},
        scope='Same successful public compile products; group adds revision/API manifest and stronger group publication. Warm prebuilt-tool workflow comparison, not an equal-failure-contract agent trial.',
        machine=dict(platform=platform.platform(),python=platform.python_version(),affinity=sorted(os.sched_getaffinity(0))))
    core=ROOT/'core';expected={r['group']:r['manifest'] for r in prior['groups']}
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(label,argv,*,emission=False):
        usage,stdout,stderr=measurement.measured(argv,out/('command-'+str(len(data['commands']))),cwd=ROOT)
        row=dict(label=label,argv=[norm(s) for s in argv],**usage,stderr=norm(stderr),stdout_bytes=len(stdout.encode()))
        if not emission:row['stdout']=norm(stdout)
        data['commands'].append(row);save()
        assert usage['exit_code']==0 and 'outcome' not in usage and not stderr,(label,stdout,stderr)
        return stdout
    save()
    try:
        families=[('plain',HERE/'program.vive'),('modules',HERE/'modules/entry.vive')]
        for iteration in range(5):
            for family,source in families:
                for calls in ('inline','shared'):
                    contract=expected[family+'-'+calls];entries=[p['entry'] for p in contract['entries']]
                    for treatment in (('separate','group') if iteration%2==0 else ('group','separate')):
                        label=str(iteration)+'-'+family+'-'+calls+'-'+treatment;directory=out/label;directory.mkdir()
                        products=directory/'products';before=len(data['commands']);started=time.perf_counter()
                        if treatment=='group':
                            response=json.loads(run(label+'-emit',[ROOT/'surface/vive','emit-core-exports',source,
                                '--calls',calls,'--output-dir',products,*[v for e in entries for v in ('--entry',e)]]))
                            manifest=json.loads((products/'manifest.json').read_text())
                            assert manifest==contract and response['core_admission']=='not-run' and response['entries']==entries
                        else:
                            products.mkdir()
                            for item in contract['entries']:
                                assert not run(label+'-'+item['entry']+'-emit',[ROOT/'surface/vive','emit-core-export',source,
                                    '--entry',item['entry'],'--calls',calls,'--output',products/item['core'],
                                    '--map',products/item['source_map']])
                        artifacts=[]
                        for item in contract['entries']:
                            entry=item['entry'];prefix=label+'-'+entry;program=products/item['core']
                            assert program.read_bytes()==(qualified/(family+'-'+calls)/item['core']).read_bytes()
                            assert (products/item['source_map']).read_bytes()==(qualified/(family+'-'+calls)/item['source_map']).read_bytes()
                            run(prefix+'-admit',[core/'.lake/build/bin/vive','check',program])
                            c=products/(entry+'.c');text=run(prefix+'-export',[core/'.lake/build/bin/nativeC','export',
                                program,'surface_export','vive_export'],emission=True)
                            assert text.encode()==(qualified/(family+'-'+calls)/(entry+'.c')).read_bytes();c.write_text(text)
                            data['commands'][-1]['exact_qualified_c']=True
                            flags=['clang-18','-std=c11','-O2','-fPIC','-I',core/'runtime'];obj=products/(entry+'.o');shared=products/(entry+'.so')
                            run(prefix+'-clang',[*flags,'-c',c,'-o',obj]);run(prefix+'-link',[*flags,'-shared',obj,'-o',shared])
                            artifacts.append(dict(entry=entry,object_bytes=obj.stat().st_size,shared_bytes=shared.stat().st_size))
                        wall=time.perf_counter()-started;commands=data['commands'][before:]
                        emitted_bytes=sum((products/item[k]).stat().st_size for item in contract['entries'] for k in ('core','source_map'))
                        if treatment=='group':emitted_bytes+=(products/'manifest.json').stat().st_size
                        data['groups'].append(dict(iteration=iteration,family=family,calls=calls,treatment=treatment,
                            commands=[r['label'] for r in commands],artifacts=artifacts,emitted_file_bytes=emitted_bytes,
                            group_wall_seconds=wall,command_elapsed_sum=sum(r['elapsed_seconds'] for r in commands),
                            user_seconds=sum(r['user_seconds'] for r in commands),system_seconds=sum(r['system_seconds'] for r in commands),
                            peak_rss_kib=max(r['max_rss_kib'] for r in commands)))
                        save()
        for family,_ in families:
            for calls in ('inline','shared'):
                rows=[r for r in data['groups'] if r['family']==family and r['calls']==calls]
                for iteration in range(5):
                    pair=[r for r in rows if r['iteration']==iteration];assert len(pair)==2 and pair[0]['artifacts']==pair[1]['artifacts']
                medians={t:statistics.median(r['command_elapsed_sum'] for r in rows if r['treatment']==t) for t in ('separate','group')}
                data['summary'][family+'-'+calls]=dict(**medians,group_to_separate_ratio=medians['group']/medians['separate'])
        import tiktoken
        data['tokenizer_version']=importlib.metadata.version('tiktoken')
        command_map={r['label']:r for r in data['commands']}
        for name in ('cl100k_base','o200k_base'):
            encoder=tiktoken.get_encoding(name);counts={}
            for group in data['groups']:
                if group['iteration']!=0:continue
                key=group['family']+'-'+group['calls']+'-'+group['treatment']
                counts[key]=sum(len(encoder.encode(json.dumps(command_map[l]['argv'],separators=(',',':'))))+len(encoder.encode(command_map[l].get('stdout','')))
                    for l in group['commands'] if l.endswith('-emit'))
            data['token_templates'][name]=counts
        assert len(data['commands'])==560 and len(data['groups'])==40
        data['status']='passed';save();print(json.dumps(data['summary'],indent=2))
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
