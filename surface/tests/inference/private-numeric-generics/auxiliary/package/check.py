"""Prepare-only auxiliary-template package/cache receiver; --execute runs 13 steps.
No native/archive, cache-hit, corruption, performance or generic-public-API claim.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
AUX=HERE.parent
ORIGINAL='56f6bb86b9cadd00b1ef9f02898e35e3f9230405'
BASE=HERE.parents[1]/'package/check.py'
spec=importlib.util.spec_from_file_location('template_package_helpers',BASE)
helpers=importlib.util.module_from_spec(spec);spec.loader.exec_module(helpers)
require,sha,exact,snapshot=helpers.require,helpers.sha,helpers.exact,helpers.snapshot


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','package-core'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):parser.add_argument('--'+name,required=True)
    parser.add_argument('--execute',action='store_true');args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],mutations=[],retired=[]);code=1
    cache=out/'owned-cache';source=None;original=None
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source/tool pin differs')
        require(args.package_core.is_absolute() and args.package_core.is_file(),'absolute prebuilt packageCore required')
        frozen_names=('candidate.vive','concrete-control.vive','CASES.json','CONTRACT.md','wrong-auxiliary.vive','mixed-argument.vive','nonscalar-auxiliary.vive','unknown-auxiliary.vive')
        selected=[HERE/n for n in ('PLAN.json','vive.toml','check.py')]+[AUX/n for n in frozen_names]
        selected += [BASE,ROOT/'vive',*[ROOT/'core/tools/packages'/n for n in ('build.py','cache.py','admission.py')]]
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for path,pin in [*[(AUX/n,ORIGINAL) for n in frozen_names],*[(HERE/n,args.packet_revision) for n in ('PLAN.json','vive.toml')]]:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',pin+':'+rel],cwd=ROOT),'frozen input differs: '+rel)
        frozen=json.loads((HERE/'PLAN.json').read_text());cases=json.loads((AUX/'CASES.json').read_text())
        counts=dict(commands=13,exit0=12,exit1=1,reference_observations=9,reused_histories=8,caches=1)
        require(frozen['original_packet']==ORIGINAL and exact(frozen['expected_counts'],counts) and len(frozen['steps'])==13,'exact 13-step forecast required')
        run_steps=[s for s in frozen['steps'] if s['command']=='run']
        require(len(cases['rows'])==8 and len(run_steps)==9,'exact reused cohort required')
        for step,row in zip(run_steps[:8],cases['rows']):
            expected=row['expected'];projection=dict(status='ok' if expected['ok'] else 'err',result=expected['words'][0] if expected['ok'] else None)
            require(expected['elements_held']==0 and len(expected['words'])==(1 if expected['ok'] else 0),'scalar frozen observation required')
            require(step['id']==row['id'] and step['entry']=='template_auxiliary.'+row['entry'] and step['inputs']==row['inputs'] and exact(step['expected'],projection),'independent frozen transport projection differs')
        original=(AUX/'candidate.vive').read_bytes();mutation=frozen['mutation'];old=mutation['replace_exact'].encode();new=mutation['with_text'].encode()
        require(original.count(old)==1,'one exact private-header anchor required')
        versions={'original':original,'wrong-auxiliary':original.replace(old,new,1)}
        public=lambda data:[line for line in data.splitlines() if line.startswith(b'pub ')]
        require(public(versions['original'])==public(versions['wrong-auxiliary']),'public declaration bytes changed')
        retained=out/'sources';retained.mkdir()
        for name,data in versions.items():(retained/(name+'.vive')).write_bytes(data)
        manifest=(HERE/'vive.toml').read_bytes();require(b'name = "template_auxiliary"' in manifest and b'surface = ["source.vive"]' in manifest,'exact module/source selection required')
        pkg=out/'ownedpkg';pkg.mkdir();(pkg/'vive.toml').write_bytes(manifest);source=pkg/'source.vive';source.write_bytes(original)
        commands=[]
        for step in frozen['steps']:
            argv=[ROOT/'vive','package',step['command'],pkg,'--cache',cache]
            if step['command']=='run':argv+=['--entry',step['entry'],'--inputs',*map(str,step['inputs'])]
            commands.append(dict(**step,argv=list(map(str,argv))))
        immutable=[*selected,*retained.glob('*.vive'),pkg/'vive.toml'];tools=[args.package_core,Path(sys.executable).resolve()]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*immutable,*tools]}
        identities={str(p):dict(sha256=sha(p),bytes=p.stat().st_size,stat=stats[str(p)]) for p in [*immutable,*tools]}
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/tools','surface/vive','vive',*blobs),'guarded tracked inputs changed')
            for path,identity in stats.items():
                s=Path(path).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==identity,'tool/input changed: '+path)
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,original_packet=ORIGINAL,input_blobs=blobs,inputs=identities,frozen_plan=frozen,commands=commands,environment={'VIVE_PACKAGE_CORE':str(args.package_core)},source_versions={n:dict(sha256=hashlib.sha256(d).hexdigest(),bytes=len(d),path=str(retained/(n+'.vive'))) for n,d in versions.items()})
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='prepared',**{k:plan[k] for k in ('revision','tools_source_declared','packet_revision','input_blobs','inputs')});save();guard()
        if not args.execute:code=0
        else:
            env=dict(os.environ,VIVE_PACKAGE_CORE=str(args.package_core),PYTHONDONTWRITEBYTECODE='1');report['status']='running';save()
            for step in commands:
                guard();wanted=versions[step['source']]
                if source.read_bytes()!=wanted:
                    before=sha(source);source.write_bytes(wanted);report['mutations'].append(dict(step=step['id'],before_sha256=before,after_sha256=sha(source)));save()
                require(source.read_bytes()==wanted,'owned source differs before target')
                row=dict(**step,source_sha256=sha(source),cache_before=snapshot(cache));start=time.monotonic()
                with subprocess.Popen(step['argv'],cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                    try:stdout,stderr=child.communicate(timeout=600)
                    except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                        os.killpg(child.pid,signal.SIGKILL);stdout,stderr=child.communicate();row.update(timed_out=isinstance(error,subprocess.TimeoutExpired),interrupted=isinstance(error,KeyboardInterrupt))
                    row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
                report['commands'].append(row)
                (out/(step['id']+'.stdout')).write_text(stdout);(out/(step['id']+'.stderr')).write_text(stderr);save()
                row['cache_after']=snapshot(cache);save();guard();require(source.read_bytes()==wanted,'owned source changed during target')
                require(not row.get('timed_out') and not row.get('interrupted'),step['id']+': interrupted/timed out')
                require(row['exit']==step['expected_exit'],step['id']+': unexpected actual exit '+str(row['exit']))
                if step['expected_exit']:
                    require(re.search(r'\b'+re.escape(step['diagnostic'])+r'\b',stdout+'\n'+stderr),step['id']+': required semantic diagnostic missing')
                else:
                    row['observed']=json.loads(stdout);save()
                    if 'expected' in step:require(exact(row['observed'],step['expected']),step['id']+': literal package observation differs')
            require(len(report['commands'])==13 and sum(r['exit']==0 for r in report['commands'])==12 and sum(r['exit']==1 for r in report['commands'])==1,'incomplete actual matrix')
            require(source.read_bytes()==original,'source not exactly restored');guard();report.update(status='passed',counts=counts,source_restored=True);code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if source is not None and original is not None:
            if source.read_bytes()!=original:source.write_bytes(original);report['failure_restore_performed']=True
            report['source_restored']=source.read_bytes()==original
        if report.get('status')=='passed' and cache.exists():
            require(cache.parent==out and not cache.is_symlink(),'owned cache boundary differs')
            files=[p for p in cache.rglob('*') if p.is_file()]
            retired=dict(path=str(cache),bytes=sum(p.stat().st_size for p in files),allocated=sum(p.stat().st_blocks*512 for p in files),snapshot=snapshot(cache))
            shutil.rmtree(cache);retired['absent']=not cache.exists();report['retired'].append(retired)
        else:report['retained_caches']=[str(cache)] if cache.exists() else []
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
