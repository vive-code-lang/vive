"""Prepare-only private-template package/cache forecast; --execute runs frozen steps.
No native/archive, cache-hit forecast, generic public API, corruption or cost claim.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sqlite3
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
ORIGINAL='87032dd6d46a63b06922f5a6af6174695d0b0f53'


def require(value,message):
    if not value:raise ValueError(message)


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(a,b):return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)


def snapshot(cache):
    """Small observational summary using maintained cache.py's read-only query."""
    database=cache/'packages.sqlite'
    result=dict(exists=database.exists(),files=[dict(path=str(p.relative_to(cache)),bytes=p.stat().st_size) for p in sorted(cache.rglob('*')) if p.is_file()]) if cache.exists() else dict(exists=False,files=[])
    if database.exists():
        try:
            with sqlite3.connect(database.as_uri()+'?mode=ro',uri=True) as db:
                rows=db.execute('SELECT kind,COUNT(*),MIN(generation),MAX(generation),SUM(LENGTH(value)) FROM artifacts GROUP BY kind ORDER BY kind').fetchall()
            result['artifacts']=[dict(kind=k,rows=n,generation_min=a,generation_max=z,value_bytes=s) for k,n,a,z,s in rows]
        except sqlite3.Error as error:
            result['observational_snapshot_error']=str(error)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','package-core'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):parser.add_argument('--'+name,required=True)
    parser.add_argument('--execute',action='store_true')
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],mutations=[],retired=[]);caches=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(args.package_core.is_absolute() and args.package_core.is_file(),'absolute prebuilt packageCore required')
        selected=[HERE/n for n in ('PLAN.json','CONTRACT.md','vive.toml','lexical-shadow.vive','check.py')]
        selected += [HERE.parent/'candidate.vive',HERE.parent/'concrete-control.vive',HERE.parent/'CASES.json',ROOT/'vive',ROOT/'core/tools/packages/build.py',ROOT/'core/tools/packages/cache.py']
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in ('PLAN.json','CONTRACT.md','vive.toml','lexical-shadow.vive'):
            rel=(HERE/name).relative_to(ROOT).as_posix()
            require((HERE/name).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen package forecast differs: '+name)
        frozen=json.loads((HERE/'PLAN.json').read_text());require(frozen['original_packet']==ORIGINAL and len(frozen['steps'])==22,'exact package forecast required')
        versions={}
        for name,file in (('original','candidate.vive'),('concrete','concrete-control.vive')):
            rel=(HERE.parent/file).relative_to(ROOT).as_posix();data=subprocess.check_output(['git','show',ORIGINAL+':'+rel],cwd=ROOT)
            require(data==(HERE.parent/file).read_bytes(),'original Source differs: '+file);versions[name]=data
        for name in ('min','wide-count'):
            mutation=frozen['source_variants'][name];old=mutation['replace_exact'].encode();new=mutation['with'].encode()
            require(versions['original'].count(old)==1,'one exact Source mutation anchor required: '+name)
            versions[name]=versions['original'].replace(old,new,1)
        versions['lexical-shadow']=(HERE/'lexical-shadow.vive').read_bytes()
        retained=out/'sources';retained.mkdir()
        for name,data in versions.items():(retained/(name+'.vive')).write_bytes(data)
        manifest=(HERE/'vive.toml').read_bytes()
        require(b'name = "generic_max"' in manifest and b'surface = ["source.vive"]' in manifest,'exact authored module/source selection required')
        packages={'candidate':out/'ownedpkg','control':out/'controlpkg'}
        cache_paths={'candidate':out/'candidate-cache','control':out/'control-cache'};caches=list(cache_paths.values())
        for lane,pkg in packages.items():
            pkg.mkdir();(pkg/'vive.toml').write_bytes(manifest)
            (pkg/'source.vive').write_bytes(versions['original' if lane=='candidate' else 'concrete'])
        commands=[]
        for step in frozen['steps']:
            lane=step.get('lane','candidate');argv=[ROOT/'vive','package',step['command'],packages[lane],'--cache',cache_paths[lane]]
            if step['command']=='run':argv+=['--entry',step['entry'],'--inputs',*map(str,step['inputs'])]
            commands.append(dict(id=step['id'],lane=lane,source=step['source'],argv=list(map(str,argv)),expected_exit=0,expected=step.get('expected')))
        # Source files are mutable only at the declared step transitions. Retained
        # versions/manifest/tool/repository inputs remain guarded throughout.
        immutable=[*selected,*sorted(retained.glob('*.vive')),*[pkg/'vive.toml' for pkg in packages.values()]]
        tools=[args.package_core,Path(sys.executable).resolve()]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*immutable,*tools]}
        identities={str(p):dict(sha256=sha(p),bytes=p.stat().st_size,stat=stats[str(p)]) for p in [*immutable,*tools]}
        guarded=['core','surface/compiler','surface/tools','surface/vive','vive',*blobs]
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded),'guarded tracked source changed')
            for path,identity in stats.items():
                p=Path(path);s=p.stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==identity,'tool/input changed: '+path)
            for pkg in packages.values():require((pkg/'vive.toml').read_bytes()==manifest,'owned manifest changed')
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,original_packet=ORIGINAL,
                  input_blobs=blobs,inputs=identities,frozen_plan=frozen,manifest=manifest.decode(),commands=commands,
                  source_versions={name:dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),path=str(retained/(name+'.vive'))) for name,data in versions.items()},
                  environment={'VIVE_PACKAGE_CORE':str(args.package_core)},expected_counts=dict(commands=22,exit0=22),
                  stats_policy='Actual check/interface JSON and read-only artifact summaries are observations, not hit-count/schema promises.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='prepared',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities)
        save();guard()
        if not args.execute:
            code=0
        else:
            env=dict(os.environ,VIVE_PACKAGE_CORE=str(args.package_core),PYTHONDONTWRITEBYTECODE='1')
            report['status']='running';save()
            for step in commands:
                guard();pkg=packages[step['lane']];source=pkg/'source.vive';wanted=versions[step['source']]
                if source.read_bytes()!=wanted:
                    before=sha(source);source.write_bytes(wanted)
                    report['mutations'].append(dict(step=step['id'],source=str(source),before_sha256=before,after_sha256=sha(source)));save()
                require(source.read_bytes()==wanted,'owned Source differs before target')
                cache=cache_paths[step['lane']]
                row=dict(**step,source_sha256=sha(source),cache_before=snapshot(cache));start=time.monotonic()
                with subprocess.Popen(step['argv'],cwd=ROOT,env=env,
                                      stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                    try:stdout,stderr=child.communicate(timeout=600)
                    except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                        os.killpg(child.pid,signal.SIGKILL);stdout,stderr=child.communicate()
                        row['timed_out']=isinstance(error,subprocess.TimeoutExpired);row['interrupted']=isinstance(error,KeyboardInterrupt)
                    row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
                report['commands'].append(row)
                (out/(step['id']+'.stdout')).write_text(stdout);(out/(step['id']+'.stderr')).write_text(stderr);save()
                row['cache_after']=snapshot(cache);save();guard();require(source.read_bytes()==wanted,'owned Source changed during target')
                require(not row.get('timed_out') and not row.get('interrupted'),step['id']+': target interrupted/timed out')
                require(row['exit']==0,step['id']+': unexpected actual exit '+str(row['exit']))
                observed=json.loads(stdout);row['observed']=observed;save()
                if isinstance(step['expected'],dict):require(exact(observed,step['expected']),step['id']+': literal package result differs')
            require(len(report['commands'])==22 and all(r['exit']==0 for r in report['commands']),'incomplete actual matrix')
            require((packages['candidate']/'source.vive').read_bytes()==versions['original'],'final candidate Source not exactly restored')
            guard();report.update(status='passed',counts=dict(commands=22,exit0=22),source_restored=True);code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if report.get('status')=='passed':
            for cache in caches:
                if cache.exists():
                    require(cache.parent==out and not cache.is_symlink(),'owned cache boundary differs')
                    files=[p for p in cache.rglob('*') if p.is_file()]
                    report['retired'].append(dict(path=str(cache),bytes=sum(p.stat().st_size for p in files),allocated=sum(p.stat().st_blocks*512 for p in files),snapshot=snapshot(cache)))
                    shutil.rmtree(cache)
        else:report['retained_caches']=[str(p) for p in caches if p.exists()]
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
