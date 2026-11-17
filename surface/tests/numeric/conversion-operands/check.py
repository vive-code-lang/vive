"""Existing short/explicit/conversion-after-Count forms; no numeric rule change.
Prepared before targets. Receipt/guard/retirement pattern follows resource gates;
this pure scalar protocol has no provider, grant, actor or resource lifecycle.
"""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]


def require(value,message):
    if not value:raise ValueError(message)


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(a,b):return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):parser.add_argument('--'+name,required=True)
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],reference=[],native=[],retired=[]);owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'controlled Linux native host required')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system CC required outside repository outputs')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ('vive','surfaceCompiler','nativeC')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        observer=ROOT/'surface/tests/host-ordering/HostReference.lean'
        frozen=[HERE/n for n in ('source.vive','CASES.json','CONTRACT.md','host.c')]
        selected=[*frozen,Path(__file__).resolve(),observer,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for path in frozen:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen packet differs: '+rel)
        paths=[*tools.values(),*selected]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in paths}
        identities={str(p):dict(sha256=sha(p),bytes=p.stat().st_size,stat=stats[str(p)]) for p in paths}
        cases=json.loads((HERE/'CASES.json').read_text());rows=cases['rows']
        require(len(rows)==len({r['id'] for r in rows})==9,'nine exact literal contexts required')
        api=deepcopy(cases['api_literal'])
        api['fingerprint']=hashlib.sha256(json.dumps(cases['api_literal'],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        source=out/'source.vive';source.write_bytes((HERE/'source.vive').read_bytes())
        for calls in ('inline','shared'):
            work=out/calls;work.mkdir()
            (work/'inputs.json').write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']]) for row in rows])+'\n')
        for path in out.rglob('*'):
            if path.is_file():
                s=path.stat();stats[str(path)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/compiler','surface/tools','surface/vive',*blobs),'guarded tracked source changed')
            for path,identity in stats.items():
                s=Path(path).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==identity,'tool/input changed: '+path)
        def register(path):
            s=path.stat();stats[str(path)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        def run(label,argv):
            guard();command=list(map(str,argv));start=time.monotonic()
            try:
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=120)
                row=dict(label=label,argv=command,expected=0,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-start)
            except subprocess.TimeoutExpired as e:
                def txt(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True;report['commands'].append(dict(label=label,argv=command,expected=0,exit=None,status='timeout',stdout=txt(e.stdout),stderr=txt(e.stderr),seconds=time.monotonic()-start));save();raise
            report['commands'].append(row);save();require(r.returncode==0,label+': unexpected exit '+str(r.returncode));guard();return r.stdout
        limits=cases['limits']+['Existing numeric policy only; no generic inference/context/range diagnostics are implemented here.','Reference publication/held0 and native scalar output/memory guards are finite observations, not a compiler/native proof.','Declared tool-source pin plus cooperative guards is not clean-room build attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,
                  cases=cases,expected_api=api,native_prototype='bool vive_numeric_run(uint64_t,uint64_t,uint64_t *)',
                  expected_counts=dict(commands=49,exit0=49,reference=18,reference_commands=2,native=36,executables=4),calls=['inline','shared'],optimizations=['0','2'],limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,limits=limits)
        observed=json.loads(run('API',[ROOT/'surface/vive','api',source,'--entry','run']))
        report['api']=observed;save();require(exact(observed,api),'exact selected API differs')
        for calls in ('inline','shared'):
            work=out/calls;core=work/'program.vive';c=work/'native.c'
            run(calls+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry','run','--calls',calls,'--output',core]);register(core)
            run(calls+'-Core',[tools['vive'],'check',core])
            observations=json.loads(run(calls+'-Reference',[args.lake,'env','lean','--run',observer,core,work/'inputs.json']))
            require(len(observations)==len(rows),'incomplete Reference batch')
            for row,obs in zip(rows,observations):
                report['reference'].append(dict(calls=calls,id=row['id'],observed=obs));save()
                expected=row['expected'];require(obs['id']==row['id'] and exact({k:obs[k] for k in expected},expected),row['id']+': Reference differs')
            c.write_text(run(calls+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_numeric_run']))
            require(re.search(r'bool\s+vive_numeric_run\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',c.read_text()),'actual native prototype differs');register(c)
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(calls+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-I',ROOT/'core/runtime',c,HERE/'host.c','-o',binary]);register(binary)
                for row in rows:
                    obs=json.loads(run(calls+'-O'+opt+'-'+row['id'],[binary,*row['inputs']]))
                    report['native'].append(dict(calls=calls,opt=opt,id=row['id'],observed=obs));save()
                    expected=dict(ok=row['expected']['ok'],words=row['expected']['words'],raw_words=row['expected']['words'] if row['expected']['ok'] else [cases['sentinel']])
                    require(exact(obs,expected),row['id']+': complete NativeJSON differs')
        require((len(report['commands']),len(report['reference']),len(report['native']),len(owned))==(49,18,36,4),'incomplete matrix')
        require(all(r['exit']==0 for r in report['commands']),'unexpected child status');guard()
        report.update(status='passed',counts=dict(commands=49,reference=18,native=36,histories=9,executables=4),command_exits={'0':49});code=0
    except Exception as e:report.update(status='failed',failure=str(e))
    finally:
        if report.get('child_timeout'):report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for path in owned:
                if path.is_file():
                    s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
