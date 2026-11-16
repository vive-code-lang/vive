#!/usr/bin/env python3
"""Alternate full separate/group export pipelines without caching providers."""
import argparse
import importlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
AV1=HERE.parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON, compiler_snapshot
measurement=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.measurement')
evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.batch.evidence')
from importlib import import_module
ENTRIES=import_module('surface.tests.libraries.borrowed-bytes.av1.batch.check').ENTRIES


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--qualified-artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    qualified=args.qualified_artifacts.resolve();prior=json.loads((qualified/'report.json').read_text());evidence.validate(prior)
    old={r['label']:r for r in prior['commands']}
    core=ROOT/'core';provider=ROOT/'ports/ffmpeg/av1_obu/header.vive'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        str(AV1.relative_to(ROOT)),'ports/ffmpeg/av1_obu'],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='internal-export-group-costs-v1',source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built,source_dirty=False,normal_admission=False,whole_agent_gate=False,
        format='export-group-cost-stdout-refs-v1',receipt_base='export-batch-qualification.json',
        qualification_source=prior['source_revision'],freeze='d89d1579',commands=[],groups=[],summary={},
        query_policy='One fresh actual provider query per treatment/group; no cross-group cache',
        scope='Warm internal prebuilt-tool pipelines only; command sums exclude receiver bookkeeping; group wall includes receipt/check/file overhead. No public-byte, cold-cache, whole-agent or application result.')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(qualified),'$QUALIFIED').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(label,argv,*,emission=False,reply=None):
        usage,stdout,stderr=measurement.measured(argv,out/('command-'+str(len(data['commands']))),cwd=ROOT)
        row=dict(label=label,argv=[norm(s) for s in argv],**usage,stderr=norm(stderr))
        if reply is not None:
            assert norm(stdout)==old[reply]['stdout'];row['stdout_reference']=reply
        elif emission:row['stdout_bytes']=len(stdout.encode())
        else:row['stdout']=norm(stdout)
        data['commands'].append(row);save()
        assert usage['exit_code']==0 and 'outcome' not in usage and not stderr,(label,stdout,stderr)
        return stdout
    save()
    try:
        with compiler_snapshot(HERE / 'emit.py') as group_emitter, compiler_snapshot(AV1 / 'emit.py') as separate_emitter:
            for iteration in range(3):
                for storage in ('ordinary','temporary','lazy'):
                    for calls in ('inline','shared'):
                        form=storage+'-'+calls
                        for treatment in (('separate','group') if iteration%2==0 else ('group','separate')):
                            label=str(iteration)+'-'+form+'-'+treatment;directory=out/label;directory.mkdir()
                            before=len(data['commands']);started=time.perf_counter();interface=directory/'interface.json'
                            interface.write_text(run(label+'-query',[core/'.lake/build/bin/declarations',provider],reply='declarations'))
                            products=directory/'products'
                            if treatment=='group':
                                run(label+'-emit',[sys.executable, group_emitter,AV1/'program.vive',
                                    '--provider',provider,'--interface',interface,'--storage',storage,'--calls',calls,
                                    '--output-dir',products,*(v for e in ENTRIES for v in ('--entry',e))],reply=form+'-group')
                            else:
                                products.mkdir()
                                for entry in ENTRIES:
                                    run(label+'-'+entry+'-emit',[sys.executable, separate_emitter,AV1/'program.vive',
                                        '--provider',provider,'--interface',interface,'--entry',entry,'--storage',storage,
                                        '--calls',calls,'--output',products/(entry+'.vive')],reply=form+'-'+entry+'-separate')
                            artifacts=[]
                            for entry in ENTRIES:
                                prefix=label+'-'+entry;program=products/(entry+'.vive')
                                run(prefix+'-admit',[core/'.lake/build/bin/vive','check',program])
                                symbol='vive_window' if entry=='window' else 'vive_source'
                                c=products/(entry+'.c');text=run(prefix+'-export',[core/'.lake/build/bin/nativeC','export',
                                    program,'surface_export',symbol],emission=True)
                                assert text.encode()==(qualified/form/'group'/(entry+'.c')).read_bytes();c.write_text(text)
                                data['commands'][-1]['exact_qualified_c']=True
                                obj=products/(entry+'.o');shared=products/(entry+'.so')
                                flags=['clang-18','-std=c11','-O2','-fPIC','-I',core/'runtime']
                                run(prefix+'-clang',[*flags,'-c',c,'-o',obj])
                                run(prefix+'-link',[*flags,'-shared',obj,'-o',shared])
                                artifacts.append(dict(entry=entry,object_bytes=obj.stat().st_size,shared_bytes=shared.stat().st_size))
                            wall=time.perf_counter()-started;commands=data['commands'][before:]
                            data['groups'].append(dict(form=form,treatment=treatment,iteration=iteration,
                                commands=[r['label'] for r in commands],artifacts=artifacts,group_wall_seconds=wall,
                                command_elapsed_sum=sum(r['elapsed_seconds'] for r in commands),
                                user_seconds=sum(r['user_seconds'] for r in commands),system_seconds=sum(r['system_seconds'] for r in commands),
                                peak_rss_kib=max(r['max_rss_kib'] for r in commands)))
                            save()
        for form in (s+'-'+c for s in ('ordinary','temporary','lazy') for c in ('inline','shared')):
            rows=[r for r in data['groups'] if r['form']==form]
            for iteration in range(3):
                pair=[r for r in rows if r['iteration']==iteration];assert len(pair)==2 and pair[0]['artifacts']==pair[1]['artifacts']
            medians={t:statistics.median(r['command_elapsed_sum'] for r in rows if r['treatment']==t) for t in ('separate','group')}
            data['summary'][form]=dict(**medians,group_to_separate_ratio=medians['group']/medians['separate'])
        assert len(data['groups'])==36 and len(data['commands'])==864
        data['status']='passed';save();print(json.dumps(data['summary'],indent=2))
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
