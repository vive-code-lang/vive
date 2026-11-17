"""Private ordinary phase loops: new fresh-instance callbacks and pure scripts.
Broader Core phase admission is unimplemented at receiver preparation; no result is implied.
"""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PACKET = 'dd6ebcbe0c59197894d55fe7192ca1567a95b988'
EXPECTED_API = {'module':'iteration_phase','profile':'scalar-0',
    'functions':{'run':{'parameters':[['limit','Count'],['mode','Mode']],
                       'result':{'Result':['Total','Code']}}},
    'domains':{'Count':[0,2],'Mode':[0,1],'Total':[0,2],'Code':[0,63]}}



def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(a, b):
    return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)


def load(path):
    spec = importlib.util.spec_from_file_location('iteration_owner_gate_sources',path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc'):
        parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source'):
        parser.add_argument('--'+name,required=True)
    args = parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='preparing',commands=[],reference=[],native=[],retired=[],apis={})
    owned,code = [],1

    def save():
        (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()

    try:
        require(sys.platform.startswith('linux'),'Linux controlled native host required')
        require(all(re.fullmatch('[0-9a-f]{40}',x) for x in (args.revision,args.tools_source)),'full source/tool-source pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'revision differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute Lake/system CC required')
        tools = {n:ROOT/'core/.lake/build/bin'/n for n in ('vive','nativeC','declarations','surfaceCompiler')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        cases = json.loads((HERE/'CASES.json').read_text())
        origins = json.loads((HERE/'ORIGINS.json').read_text())
        provider = out/'provider-native.vive'
        reference = ROOT/'surface/tests/host-ordering/HostReference.lean'
        selected = [Path(__file__).resolve(),HERE/'sources.py',HERE/'CASES.json',HERE/'CONTRACT.md',HERE/'ORIGINS.json',
                    HERE/'provider-native.vive',HERE/'source_corrections.py',HERE/'SOURCE-CORRECTIONS.json',HERE/'actor.c',HERE/'actor.h',HERE/'reference.py',HERE/'host.c',HERE/'RUNTIME.md',
                    reference,ROOT/'surface/vive',ROOT/'core/lean-toolchain',
                    *[ROOT/p for p in origins['references']],*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs = {}
        for path in selected:
            relative = path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+relative],cwd=ROOT),'tracked input differs: '+relative)
            blobs[relative] = git('rev-parse',args.revision+':'+relative)
        for path in HERE.iterdir():
            if path.name in ('sources.py','CASES.json','CONTRACT.md','ORIGINS.json','provider-native.vive'):
                require(path.read_bytes()==subprocess.check_output(['git','show',PACKET+':'+path.relative_to(ROOT).as_posix()],cwd=ROOT),'frozen packet differs: '+path.name)
        for relative,identity in origins['references'].items():
            require(sha(ROOT/relative)==identity['sha256'] and blobs[relative]==identity['git_blob'],'original input differs: '+relative)
        guarded = ['core','surface/compiler','surface/tools','surface/vive',*blobs]
        stats = {str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*tools.values(),*selected]}
        identities = {str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in [*tools.values(),*selected]}
        env = dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))

        def register(path):
            s = path.stat()
            stats[str(path)] = (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)

        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded),'guarded tracked source changed')
            for path,before in stats.items():
                s = Path(path).stat()
                require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==before,'tool/input changed: '+path)

        def run(label,argv,expected=0):
            guard()
            command=list(map(str,argv));started=time.monotonic()
            try:
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row=dict(label=label,argv=command,expected=expected,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-started)
            except subprocess.TimeoutExpired as error:
                def text(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True
                report['commands'].append(dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=text(error.stdout),stderr=text(error.stderr),seconds=time.monotonic()-started))
                save();raise
            report['commands'].append(row);save()
            require(r.returncode==expected,label+': unexpected exit '+str(r.returncode))
            guard();return r.stdout

        sources = load(HERE/'source_corrections.py')
        scripts_recipe = load(HERE/'reference.py')
        correction = json.loads((HERE/'SOURCE-CORRECTIONS.json').read_text())
        require(correction['original_packet']==PACKET and correction['correction']==sources.CORRECTION,'source correction identity differs')
        for name,identity in correction['original_files_preserved'].items():
            require(sha(HERE/name)==identity['sha256'] and blobs[(HERE/name).relative_to(ROOT).as_posix()]==identity['git_blob'],'original correction input differs: '+name)
        rows=deepcopy(cases['rows'])
        require(len(rows)==len({r['id'] for r in rows})==8,'eight literal contexts required')
        require(cases['publication']['all_rows_held_after']==0,'held0 contract differs')
        for row in rows:
            require(row['script']['second'] in scripts_recipe.SCRIPTS,'unknown frozen script')
            require(len(row['expected']['words'])==2,'two full publication words required')
        provider.write_text(sources.native_provider())
        providers=out/'providers';providers.mkdir()
        scripts={}
        for row in rows:
            script=providers/(row['id']+'.vive')
            script.write_text(scripts_recipe.source(row['script']))
            scripts[row['id']]=script
        clients,cells,scripted = {},[],[]
        for treatment in ('unrolled','count'):
            work=out/treatment;work.mkdir()
            source=work/'source.vive';source.write_text(sources.source(treatment));clients[treatment]=source
            for calls in ('inline','shared'):
                directory=work/calls;directory.mkdir()
                cells.append((treatment,calls,directory))
                for row in rows:
                    study=directory/row['id'];study.mkdir()
                    tape=study/'input.json';tape.write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']])])+'\n')
                    scripted.append((treatment,calls,row,scripts[row['id']],tape,study/'program.vive'))
        for path in out.rglob('*'):
            if path.is_file():register(path)
        limits = ['Eight independently frozen contexts repeated across two treatments/two call modes/two native optimizations; repetitions are observations, not new histories.',
                  'Fresh multi-generation actor is NEW: actual callback events/state/bytes/phase/IDs, no W17 singleton reset/reuse and no real OS/file proof.',
                  'Actor script selects callback outcomes; it does not read CASES, expected outputs, Source or compiler. Reference pure scripts emit values but observe no native events.',
                  'Exact Source nominal/finalizer authority does not follow physical aliasing. No incoming/carried/extraowner/helper/using/bind/header/nested/public phase permission.',
                  'Broader Core phase condition is UNIMPLEMENTED at receiver preparation. This protocol is not a compiler-admission or implementation result.',
                  'Selected input/tool guards are cooperative, not clean-room/full SDK attestation. No new production ABI/runtime or cost/performance claim.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,input_blobs=blobs,inputs=identities,
                  rows=rows,script_protocol=scripts_recipe.SCRIPTS,expected_api=EXPECTED_API,source_correction=correction,
                  treatments=['unrolled','count'],calls=['inline','shared'],optimizations=['0','2'],
                  expected_counts=dict(reference=32,native=64,cells=4,executables=8,commands=197,exit0=193,exit1=4),limits=limits,
                  native_prototype='bool vive_iteration_run(uint64_t,uint64_t,uint64_t *,uint64_t *)',
                  while_scope='Component Source/API/Core only; no duplicate runtime cohort',
                  callback_actor='New two-generation private ordinary phase observer; exact Source names remain distinct',
                  boundaries='Queue actual trap retains oldClean; selected Code64 refines only after returnedUncertain tracked; consuming releaseErr7 preserves primaryfalse',
                  memory=dict(sentinels=[987654321,123456789],canaries=[1234605616436508552,72340172838076673,9833440827789222417]))
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,input_blobs=blobs,inputs=identities,source_correction=correction,limits=limits)
        run('native-provider-Core',[tools['vive'],'check',provider])
        for ident,script in scripts.items():
            run(ident+'-provider-Core',[tools['vive'],'check',script])
        before=json.loads(run('provider-before',[tools['declarations'],'--snapshot',provider]))
        options=['--entry','run','--core-query','compiled','--lake',args.lake]
        for treatment,source in clients.items():
            actual=json.loads(run(treatment+'-API',[ROOT/'surface/vive','api',source,*options,'--core-library',provider]))
            expected=dict(EXPECTED_API)
            expected['fingerprint']=hashlib.sha256(json.dumps(EXPECTED_API,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
            require(exact(actual,expected),'exact selected Result API/fingerprint differs')
            report['apis'][treatment]=actual;save()


        def emit(label,treatment,calls,library,target):
            run(label,[ROOT/'surface/vive','emit-core-export',clients[treatment],*options,'--calls',calls,'--core-library',library,'--output',target])
            register(target);run(label+'-Core',[tools['vive'],'check',target])

        for treatment,calls,row,script,tape,core in scripted:
            label=treatment+'-'+calls+'-'+row['id']
            emit(label,treatment,calls,script,core)
            obs=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reference,core,tape]))
            report['reference'].append(dict(treatment=treatment,calls=calls,id=row['id'],observed=obs));save()
            expected=dict(ok=row['expected']['ok'],words=row['expected']['words'] if row['expected']['ok'] else [],elements_held=0)
            require(len(obs)==1 and obs[0]['id']==row['id'] and exact({k:obs[0][k] for k in expected},expected),label+': Reference differs')
        for treatment,calls,work in cells:
            label=treatment+'-'+calls;core=work/'native.vive';c=work/'native.c'
            emit(label+'-native',treatment,calls,provider,core)
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_iteration_run','--trust-foreign-module',provider]))
            require(re.search(r'bool\s+vive_iteration_run\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',c.read_text()),'actual Result export prototype differs')
            register(c)
            run(label+'-missing-grant',[tools['nativeC'],'export',core,'surface_export','vive_iteration_run'],expected=1)
            require('requires host trust for declaring module' in report['commands'][-1]['stderr'],'unrelated missing-grant refusal')
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-I',ROOT/'core/runtime','-I',HERE,'-include',HERE/'actor.h',c,HERE/'actor.c',HERE/'host.c','-o',binary]);register(binary)
                for row in rows:
                    script=row['script']
                    observed=json.loads(run(label+'-O'+opt+'-'+row['id'],[binary,*row['inputs'],scripts_recipe.SCRIPTS[script['second']]]))
                    report['native'].append(dict(treatment=treatment,calls=calls,opt=opt,id=row['id'],observed=observed));save()
                    expected=dict(ok=row['expected']['ok'],words=row['expected']['words'] if row['expected']['ok'] else [],raw_words=row['expected']['words'],
                                  actor={k:row['expected'][k] for k in ('events','instances')})
                    require(exact(observed,expected),row['id']+': full NativeJSON differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',provider]))),'provider before/after differs')
        require((len(report['reference']),len(report['native']),len(owned),len(report['commands']))==(32,64,8,197),'incomplete matrix')
        exits={str(x):sum(c['exit']==x for c in report['commands']) for x in (0,1)}
        require(exits=={'0':193,'1':4} and all(c['exit']==c['expected'] for c in report['commands']),'incomplete expected status matrix')
        guard();report.update(status='passed',counts=dict(reference=32,native=64,contexts=8,new_fresh_instance_actor=True,cells=4,executables=8,commands=197),command_exits=exits);code=0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):
            report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for path in owned:
                if path.is_file():
                    s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':
    raise SystemExit(main())
