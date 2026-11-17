"""Positive-only private numeric instance/runtime comparison against frozen controls.
Prepared before targets. Existing numeric/resource receiver patterns are reused;
no host order, generic package/cache/edit, lifecycle, fault or cost qualification.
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
PACKET='87032dd6d46a63b06922f5a6af6174695d0b0f53'
CORRECTION='8ab10facf5377f2b1b26d68c1a9ad4faee04538a'
FROZEN=['candidate.vive','concrete-control.vive','core-control.vive','max-word-core.vive',
        'mixed-actuals.vive','per-instance-literal.vive','CASES.json','CONTRACT.md','ORIGINS.json']
ADDED=['core-control-corrected.vive','CORE-CONTROL-CORRECTION.json']
TREATMENTS={
    'candidate':dict(source='candidate.vive',revision=PACKET),
    'concrete-control':dict(source='concrete-control.vive',revision=PACKET),
    'core-control-corrected':dict(source='core-control-corrected.vive',revision=CORRECTION)}
SENTINEL=18446744073709551614
CANARIES=[1234605616436508552,9833440827789222417]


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
    report=dict(status='preparing',commands=[],reference=[],native=[],apis={},cells=[],retired=[])
    owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'controlled Linux native host required')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source)),'full source/tool pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system CC required outside repository outputs')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ('vive','surfaceCompiler','nativeC','declarations')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        observer=ROOT/'surface/tests/host-ordering/HostReference.lean'
        selected=[HERE/n for n in [*FROZEN,*ADDED,'ADOPTION.json','DECISIONS.md','host.c','check.py']]
        selected += [observer,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for revision,names in ((PACKET,FROZEN),(CORRECTION,ADDED)):
            for name in names:
                path=HERE/name;rel=path.relative_to(ROOT).as_posix()
                require(path.read_bytes()==subprocess.check_output(['git','show',revision+':'+rel],cwd=ROOT),'frozen input differs: '+name)
        adoption=json.loads((HERE/'ADOPTION.json').read_text())
        require(adoption['schema']=='private-numeric-template-adoption-1' and adoption['packet_revision']==PACKET and adoption['core_control_revision']==CORRECTION,'adoption pins differ')
        require(exact(adoption['treatments'],TREATMENTS),'adoption treatment map differs')
        correction=json.loads((HERE/'CORE-CONTROL-CORRECTION.json').read_text())
        require(correction['correction_source']==TREATMENTS['core-control-corrected']['source'],'corrected Source selection differs')
        for name,identity in correction['original_profile_files_preserved'].items():
            rel=(HERE/name).relative_to(ROOT).as_posix()
            require(sha(HERE/name)==identity['sha256'] and blobs[rel]==identity['git_blob'],'original corrected-control association differs: '+name)
        origins=json.loads((HERE/'ORIGINS.json').read_text())
        for rel,identity in origins['references'].items():
            data=subprocess.check_output(['git','show',PACKET+':'+rel],cwd=ROOT)
            require(hashlib.sha256(data).hexdigest()==identity['sha256'] and git('rev-parse',PACKET+':'+rel)==identity['git_blob'],'historical origin differs: '+rel)
        paths=[*tools.values(),*selected]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in paths}
        identities={str(p):dict(sha256=sha(p),bytes=p.stat().st_size,stat=stats[str(p)]) for p in paths}
        guarded=['core','surface/compiler','surface/tools','surface/vive',*blobs]
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def register(path):
            s=path.stat();stats[str(path)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded),'guarded tracked source changed')
            for path,identity in stats.items():
                s=Path(path).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==identity,'tool/input changed: '+path)
        def run(label,argv):
            guard();command=list(map(str,argv));start=time.monotonic()
            try:
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row=dict(label=label,argv=command,expected=0,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-start)
            except subprocess.TimeoutExpired as e:
                def txt(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True;report['commands'].append(dict(label=label,argv=command,expected=0,exit=None,status='timeout',stdout=txt(e.stdout),stderr=txt(e.stderr),seconds=time.monotonic()-start));save();raise
            report['commands'].append(row);save();require(r.returncode==0,label+': unexpected exit '+str(r.returncode));guard();return r.stdout
        cases=json.loads((HERE/'CASES.json').read_text());rows=cases['positive_literals']
        require(len(rows)==8 and all(row['expected']['ok'] and len(row['expected']['words'])==1 for row in rows),'eight positive scalar literals required')
        entries=list(cases['api_literal']['functions'])
        require(entries==['run_count','run_byte','run_twin','run_repeated','run_literals'],'five concrete entries required')
        grouped={entry:[r for r in rows if r['entry']==entry] for entry in entries}
        arities={entry:len(cases['api_literal']['functions'][entry]['parameters']) for entry in entries}
        require([len(grouped[e]) for e in entries]==[2,2,2,1,1] and [arities[e] for e in entries]==[2,2,2,2,0],'frozen entry literals/arity differ')
        expected_api=deepcopy(cases['api_literal'])
        expected_api['fingerprint']=hashlib.sha256(json.dumps(cases['api_literal'],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        provider=out/'provider.vive';provider.write_bytes((HERE/'max-word-core.vive').read_bytes())
        clients={};cells=[]
        for treatment,selection in TREATMENTS.items():
            directory=out/treatment;directory.mkdir()
            source=directory/'source.vive';source.write_bytes((HERE/selection['source']).read_bytes());clients[treatment]=source
            for entry in entries:
                for calls in ('inline','shared'):
                    work=directory/entry/calls;work.mkdir(parents=True)
                    tape=work/'inputs.json'
                    tape.write_text(json.dumps([dict(id=entry+'-'+str(i),procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']]) for i,row in enumerate(grouped[entry])])+'\n')
                    cells.append((treatment,entry,calls,work))
        for path in out.rglob('*'):
            if path.is_file():register(path)
        limits=adoption['limits']+['Eight original literals repeated across three treatments/two modes/two native opts, not additional independent histories.',
                'Order/overflow/negative forecasts remain unrun here; no counter/callback/effect/entry/lifecycle/generic package/edit/cache observations.',
                'All literals succeed; MAX-1 sentinel is initialized and raw output checked, but this gate does not qualify a deliberate native false-publication path.',
                'Pure max_word has no foreign dependency or trust grant. Corrected control includes all Result/Code/wrapper source accounting; old raw scalar control/failure remain unchanged.',
                'Checked/Core/native product comparison is bounded behavior, not a new Source theorem, unique optimum, token/size/speed/whole-agent gain.',
                'Declared tool-source pin and cooperative input guards are not clean-room build attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,core_control_revision=CORRECTION,
                  input_blobs=blobs,inputs=identities,adoption=adoption,core_control_correction=correction,
                  positive_literals=rows,expected_api=expected_api,arities=arities,sentinel=SENTINEL,canaries=CANARIES,
                  calls=['inline','shared'],optimizations=['0','2'],reference_cwd=str(ROOT/'core'),
                  native_prototypes={'arity0':'bool vive_generic_run(uint64_t *)','arity2':'bool vive_generic_run(uint64_t,uint64_t,uint64_t *)'},
                  expected_counts=dict(commands=282,exit0=282,reference_commands=30,reference=48,native=96,cells=30,executables=60),limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,core_control_revision=CORRECTION,input_blobs=blobs,inputs=identities,adoption=adoption,limits=limits)
        run('provider-Core',[tools['vive'],'check',provider])
        before=json.loads(run('provider-before',[tools['declarations'],'--snapshot',provider]))
        options=['--core-library',provider,'--core-query','compiled','--lake',args.lake]
        for treatment,source in clients.items():
            observed=json.loads(run(treatment+'-API',[ROOT/'surface/vive','api',source,*options]))
            report['apis'][treatment]=observed;save();require(exact(observed,expected_api),treatment+': exact five-entry API differs')
        for treatment,entry,calls,work in cells:
            label=treatment+'-'+entry+'-'+calls;core=work/'program.vive';c=work/'native.c';arity=arities[entry]
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',clients[treatment],*options,'--entry',entry,'--calls',calls,'--output',core]);register(core)
            run(label+'-Core',[tools['vive'],'check',core])
            observations=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',observer,core,work/'inputs.json']))
            require(len(observations)==len(grouped[entry]),label+': incomplete Reference batch')
            for i,(literal,observed) in enumerate(zip(grouped[entry],observations)):
                report['reference'].append(dict(treatment=treatment,entry=entry,calls=calls,inputs=literal['inputs'],observed=observed));save()
                require(observed['id']==entry+'-'+str(i) and exact({k:observed[k] for k in literal['expected']},literal['expected']),label+': Reference differs')
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_generic_run']))
            params=(r'uint64_t\s+\w+\s*,\s*'*arity)+r'uint64_t\s*\*\s*\w+'
            require(re.search(r'bool\s+vive_generic_run\s*\(\s*'+params+r'\s*\)\s*\{',c.read_text()),label+': actual native prototype differs');register(c)
            report['cells'].append(dict(treatment=treatment,entry=entry,calls=calls,arity=arity,core=str(core),core_sha256=sha(core),c=str(c),c_sha256=sha(c)));save()
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-DVIVE_GENERIC_ARITY='+str(arity),'-I',ROOT/'core/runtime',c,HERE/'host.c','-o',binary]);register(binary)
                for literal in grouped[entry]:
                    observed=json.loads(run(label+'-O'+opt+'-'+','.join(map(str,literal['inputs'])),[binary,*literal['inputs']]))
                    report['native'].append(dict(treatment=treatment,entry=entry,calls=calls,opt=opt,inputs=literal['inputs'],observed=observed));save()
                    expected=dict(ok=literal['expected']['ok'],words=literal['expected']['words'],raw_words=literal['expected']['words'])
                    require(exact(observed,expected),label+': complete NativeJSON differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',provider]))),'provider before/after differs')
        require((len(report['commands']),len(report['reference']),len(report['native']),len(report['cells']),len(owned))==(282,48,96,30,60),'incomplete matrix')
        require(all(row['exit']==0 for row in report['commands']),'unexpected child status');guard()
        report.update(status='passed',counts=dict(commands=282,reference_commands=30,reference=48,native=96,cells=30,executables=60,histories=8),command_exits={'0':282});code=0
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
