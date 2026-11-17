"""Bounded global-finalizer Source/Core gate and pure scalar product observations.
Unrun at preparation. Old invalid emitted Core failed closed; no unsafe native
execution or lifecycle/terminal-chain claim. Guard/receipt/retirement pattern
adapted from resources/iteration-local-transitions/check.py; no actor is linked.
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
PACKET='632e0fead7f11a07edf7935801920e278886a09e'
SENTINELS=[987654321,123456789]
CANARIES=[1234605616436508552,72340172838076673,9833440827789222417]
FROZEN=['provider.vive','owner-on-ok.vive','owner-on-error.vive','ordinary-repack.vive',
        'copyable-nonzero-payload.vive','CASES.json','CONTRACT.md','ORIGINS.json']


def require(value,message):
    if not value:raise ValueError(message)


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source'):parser.add_argument('--'+name,required=True)
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],reference=[],native=[],apis={},retired=[])
    owned=[];code=1

    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'controlled Linux native host required')
        require(all(re.fullmatch('[0-9a-f]{40}',p) for p in (args.revision,args.tools_source)),'full revision/tool-source pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system CC must be outside repository outputs')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ('vive','nativeC','declarations','surfaceCompiler')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        reference=ROOT/'surface/tests/host-ordering/HostReference.lean'
        selected=[HERE/n for n in FROZEN]+[Path(__file__).resolve(),HERE/'host.c',reference,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in FROZEN:
            path=HERE/name;rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',PACKET+':'+rel],cwd=ROOT),'frozen packet changed: '+name)
        cases=json.loads((HERE/'CASES.json').read_text());origins=json.loads((HERE/'ORIGINS.json').read_text())
        # Historical compiler references belong to the frozen packet, NOT current
        # implementation bytes: the intended global guard changes Check.lean.
        for rel,identity in origins['references'].items():
            data=subprocess.check_output(['git','show',PACKET+':'+rel],cwd=ROOT)
            require(hashlib.sha256(data).hexdigest()==identity['sha256'] and git('rev-parse',PACKET+':'+rel)==identity['git_blob'],'historical origin differs: '+rel)
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*tools.values(),*selected]}
        identities={str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in [*tools.values(),*selected]}
        guarded=['core','surface/compiler','surface/tools','surface/vive',*blobs]
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))

        def register(path):
            s=path.stat();stats[str(path)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)

        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded),'guarded tracked source changed')
            for path,identity in stats.items():
                s=Path(path).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==identity,'tool/input changed: '+path)

        def run(label,argv,expected=0):
            guard();command=list(map(str,argv));start=time.monotonic()
            try:
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row=dict(label=label,argv=command,expected=expected,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-start)
            except subprocess.TimeoutExpired as error:
                def txt(value):return value.decode(errors='replace') if isinstance(value,bytes) else value or ''
                report['child_timeout']=True
                report['commands'].append(dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=txt(error.stdout),stderr=txt(error.stderr),seconds=time.monotonic()-start));save();raise
            report['commands'].append(row);save()
            require(r.returncode==expected,label+': unexpected exit '+str(r.returncode));guard();return r.stdout

        require([r['id'] for r in cases['cases']]==['owner-on-ok','owner-on-error','ordinary-repack','copyable-nonzero-payload'],'four exact cases required')
        negatives=cases['cases'][:2];positives=cases['cases'][2:]
        expected_api=deepcopy(cases['api_literal'])
        expected_api['fingerprint']=hashlib.sha256(json.dumps(cases['api_literal'],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        provider=out/'provider.vive';provider.write_bytes((HERE/'provider.vive').read_bytes())
        clients={};cells=[]
        for row in cases['cases']:
            directory=out/row['id'];directory.mkdir()
            source=directory/'source.vive';source.write_bytes((HERE/row['source']).read_bytes());clients[row['id']]=source
            for calls in ('inline','shared'):
                work=directory/calls;work.mkdir()
                if row in positives:
                    cells.append((row,calls,work))
                    for literal in row['future_Reference_literals']:
                        gate=literal['inputs'][0]
                        tape=work/('gate'+str(gate)+'.json')
                        tape.write_text(json.dumps([dict(id=row['id']+'-'+str(gate),procedure='surface_export',inputs=[dict(kind='word',value=gate)])])+'\n')
        for path in out.rglob('*'):
            if path.is_file():register(path)
        limits=['Four frozen Source contract cases; two pure positive products repeated across gates/modes/opts, not new resource histories.',
                'Original bad Core failed closed and is never executed. New Source rejection is an earlier global check, not a new compiler proof or unsafe-native finding.',
                'Result publication/raw sentinels/canaries only; no native actor, resource lifecycle, terminal count/entry timing or recursive cleanup-chain observation.',
                'Copyable Payload5 designation and legitimate repack_ok operation must remain allowed; no record ABI, explicit transfer, numeric rule or general type-policy change.',
                'Pure Core has no foreign grants; no missing-grant command or native owning export is claimed.',
                'Reference cwd is core; previous Root unknown-Vive cwd failure is retained separately, never relabeled.',
                'Tool-source pin is declared provenance plus guarded tool/input identities, not clean-room build attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,input_blobs=blobs,inputs=identities,
                  cases=cases,expected_api=expected_api,negative_code='S_RESOURCE',negative_message=cases['diagnostic_proposal']['message'],
                  calls=['inline','shared'],optimizations=['0','2'],sentinels=SENTINELS,canaries=CANARIES,
                  native_prototype='bool vive_fin_run(uint64_t,uint64_t *,uint64_t *)',reference_cwd=str(ROOT/'core'),
                  expected_counts=dict(commands=55,exit0=49,exit2=6,reference=8,native=16,cells=4,executables=8),limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,input_blobs=blobs,inputs=identities,limits=limits)
        options=['--entry','run','--core-query','compiled','--lake',args.lake,'--core-library',provider]
        run('provider-Core',[tools['vive'],'check',provider])
        before=json.loads(run('provider-before',[tools['declarations'],'--snapshot',provider]))

        def refusal(label,argv):
            run(label,argv,expected=2);row=report['commands'][-1]
            require('S_RESOURCE' in row['stdout']+row['stderr'] and cases['diagnostic_proposal']['message'] in row['stdout']+row['stderr'],label+': unrelated refusal')

        for row in negatives:
            name=row['id'];source=clients[name]
            refusal(name+'-API',[ROOT/'surface/vive','api',source,*options])
            for calls in ('inline','shared'):
                target=out/name/calls/'refused.vive';require(not target.exists(),'negative artifact existed before refusal')
                refusal(name+'-'+calls+'-emit',[ROOT/'surface/vive','emit-core-export',source,*options,'--calls',calls,'--output',target])
                require(not target.exists(),name+': refused emit left a Core artifact')
        for row in positives:
            name=row['id']
            api=json.loads(run(name+'-API',[ROOT/'surface/vive','api',clients[name],*options]))
            report['apis'][name]=api;save();require(exact(api,expected_api),name+': exact selected API differs')
        for row,calls,work in cells:
            name=row['id'];label=name+'-'+calls;core=work/'program.vive';c=work/'native.c'
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',clients[name],*options,'--calls',calls,'--output',core]);register(core)
            run(label+'-Core',[tools['vive'],'check',core])
            for literal in row['future_Reference_literals']:
                gate=literal['inputs'][0];obs=json.loads(run(label+'-Reference-'+str(gate),[args.lake,'env','lean','--run',reference,core,work/('gate'+str(gate)+'.json')]))
                report['reference'].append(dict(case=name,calls=calls,gate=gate,observed=obs));save()
                expected={k:literal[k] for k in ('ok','words','elements_held')}
                require(len(obs)==1 and obs[0]['id']==name+'-'+str(gate) and exact({k:obs[0][k] for k in expected},expected),label+': Reference differs')
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_fin_run']))
            require(re.search(r'bool\s+vive_fin_run\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',c.read_text()),'actual native Result prototype differs');register(c)
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-I',ROOT/'core/runtime',c,HERE/'host.c','-o',binary]);register(binary)
                for literal in row['future_Reference_literals']:
                    gate=literal['inputs'][0];obs=json.loads(run(label+'-O'+opt+'-'+str(gate),[binary,gate]))
                    report['native'].append(dict(case=name,calls=calls,opt=opt,gate=gate,observed=obs));save()
                    expected=dict(ok=literal['ok'],words=literal['words'],raw_words=literal['words'] if literal['ok'] else SENTINELS)
                    require(exact(obs,expected),label+': full scalar NativeJSON differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',provider]))),'provider before/after differs')
        require((len(report['commands']),len(report['reference']),len(report['native']),len(owned))==(55,8,16,8),'incomplete matrix')
        exits={str(code):sum(row['exit']==code for row in report['commands']) for code in (0,2)}
        require(exits=={'0':49,'2':6} and all(row['exit']==row['expected'] for row in report['commands']),'incomplete expected status matrix')
        guard();report.update(status='passed',counts=dict(commands=55,reference=8,native=16,cells=4,executables=8),command_exits=exits);code=0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for path in owned:
                if path.is_file():
                    s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
