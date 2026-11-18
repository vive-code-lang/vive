"""Six frozen numeric scalar-match binding histories; Bool remains Source/API only."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
ARITHMETIC=ROOT/'surface/tests/inference/private-numeric-generics/arithmetic'
spec=importlib.util.spec_from_file_location('_scalar_match_value_arithmetic',ARITHMETIC/'runtime.py')
sys.dont_write_bytecode=True
arithmetic=importlib.util.module_from_spec(spec);sys.modules[spec.name]=arithmetic;spec.loader.exec_module(arithmetic)
require,sha,exact,word=arithmetic.require,arithmetic.sha,arithmetic.exact,arithmetic.word
SENTINEL,CANARIES=987654321,arithmetic.CANARIES
HOST=HERE/'host.c'
QUALIFIED_HOST=ROOT/'surface/tests/returned-match/host.c'
TREATMENTS={'candidate':'candidate.vive','control':'control.vive'}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):parser.add_argument('--'+name,required=True)
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],apis={},reference=[],native=[],cells=[],retired=[]);owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'controlled Linux native host required')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system C compiler required outside repository outputs')
        tools={name:ROOT/'core/.lake/build/bin'/name for name in ('vive','surfaceCompiler','nativeC')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        observer=ROOT/'surface/tests/host-ordering/HostReference.lean'
        frozen=['candidate.vive','control.vive','CASES.json','SEAMS.md','NEGATIVES.json']
        selected=[HERE/name for name in [*frozen,'runtime.py','host.c']]
        selected += [ARITHMETIC/'runtime.py',ARITHMETIC/'host.c',QUALIFIED_HOST,ARITHMETIC.parent/'check.py',observer,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in frozen:
            rel=(HERE/name).relative_to(ROOT).as_posix()
            require((HERE/name).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen scalar-match packet differs: '+name)
        cases=json.loads((HERE/'CASES.json').read_text())
        require(cases['schema']=='scalar-match-value-forecast-1' and cases['treatments']==list(TREATMENTS),'wrong scalar-match-value packet')
        entries=['run']  # truth is frozen Source/API-only; never a runtime entry here.
        require(set(cases['api_literal']['functions'])=={'run','truth'} and cases['api_literal']['functions']['truth']['result']=='Bool','frozen Source/API-only Bool boundary differs')
        arities={name:len(cases['api_literal']['functions'][name]['parameters']) for name in entries}
        require(entries==['run'] and arities=={'run':2} and cases['api_literal']['functions']['run']['result']=='Out','two input words/one scalar output required')
        require(HOST.read_bytes()==QUALIFIED_HOST.read_bytes(),'host must reuse exact qualified987654321 scalar observer')
        require(SENTINEL==987654321 and CANARIES==[1234605616436508552,9833440827789222417],'native frame differs')
        rows=[]
        for raw in cases['rows']:
            reference=dict(ok=raw['expected']['ok'],words=[word(v) for v in raw['expected']['words']],elements_held=raw['expected']['elements_held'])
            require(raw['native_sentinel']==SENTINEL,'frozen false sentinel differs')
            native=dict(ok=reference['ok'],words=reference['words'],raw_words=reference['words'] if reference['ok'] else [SENTINEL])
            require(type(reference['ok']) is bool and type(native['ok']) is bool,'literal bool required')
            require(reference['ok']==native['ok'] and reference['words']==native['words'] and reference['elements_held']==0,'independent publication literals conflict')
            require(len(reference['words'])==(1 if reference['ok'] else 0) and len(native['raw_words'])==1,'single-word publication shape differs')
            inputs=[word(v) for v in raw['inputs']]
            require(raw['entry'] in entries and len(inputs)==arities[raw['entry']],'literal input arity differs')
            rows.append(dict(id=raw['id'],entry=raw['entry'],inputs=inputs,expected=reference,native=native))
        require(len(rows)==6 and sum(r['expected']['ok'] for r in rows)==4 and len({r['id'] for r in rows})==6,'six unique histories/four success-twotrap required')
        grouped={entry:[r for r in rows if r['entry']==entry] for entry in entries}
        require(len(grouped['run'])==6,'six histories for one concrete entry required')
        expected_api=dict(cases['api_literal'])
        expected_api['fingerprint']=hashlib.sha256(json.dumps(cases['api_literal'],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        clients={};cells=[]
        for treatment,file in TREATMENTS.items():
            directory=out/treatment;directory.mkdir();source=directory/'source.vive';source.write_bytes((HERE/file).read_bytes());clients[treatment]=source
            for entry in entries:
                for calls in ('inline','shared'):
                    work=directory/entry/calls;work.mkdir(parents=True)
                    tape=[dict(id=r['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in r['inputs']]) for r in grouped[entry]]
                    (work/'inputs.json').write_text(json.dumps(tape)+'\n')
                    cells.append((treatment,entry,calls,work))
        immutable=[*tools.values(),*selected,*[p for p in out.rglob('*') if p.is_file()]]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in immutable}
        identities={str(p):dict(sha256=sha(p),bytes=p.stat().st_size,stat=stats[str(p)]) for p in immutable}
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
            guard();command=list(map(str,argv));start=time.monotonic();row=dict(label=label,argv=command,cwd=str(ROOT/'core'),expected_exit=0)
            with subprocess.Popen(command,cwd=ROOT/'core',env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                try:stdout,stderr=child.communicate(timeout=600)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    os.killpg(child.pid,signal.SIGKILL);stdout,stderr=child.communicate();row['timeout_or_interrupt']=type(error).__name__
                row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
            report['commands'].append(row);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save()
            require(not row.get('timeout_or_interrupt') and row['exit']==0,label+': actual child exit '+str(row['exit']));guard();return stdout
        limits=['Six numeric histories repeated across two treatments/two modes/O0O2 yield24Reference/48native observations, not additional histories.', 'Only run(n,mode)->Out is requested as export and executed; truth(n)->Bool remains Source/API admission only, no incidental/unexecuted Bool code receives runtime credit.', 'Positive2..9 typed binding and post-join Out addition retain independent outputs. Four successes and two selected arithmetic traps stay distinct; frozen false sentinel987654321.', 'The existing returned-match scalar host is reused byte-identically, including two canaries and sentinel; no new independent observer or calibrated raw oracle.', 'These pure histories do not prove temporal single evaluation/effects, resource custody or general join initialization. Fresh vacant scalar join/no fake Source default is separate Source/Core structural scope.', 'Initial known copyable domain/Bool scalar match binding only; no broad expression/owning/record/Result/publicABI/profile, tokenizer/performance/native theorem/whole-agent claim.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,
                  frozen_cases=cases,decoded_literals=rows,expected_wire_API=expected_api,host_reuse="byte-identical returned-match/host.c qualified987654321 frame; no new sentinel adaptation",Bool_scope="Source/API only; no truth entry is requested or executed by this receiver",calls=['inline','shared'],optimizations=['0','2'],
                  reference_cwd=str(ROOT/'core'),sentinel=SENTINEL,canaries=CANARIES,
                  prototypes={'2':'bool vive_arithmetic_run(uint64_t,uint64_t,uint64_t*)'},
                  expected_counts=dict(commands=76,exit0=76,Source_checks=2,API_queries=2,reference_commands=4,reference=24,native=48,cells=4,executables=8,histories=6),limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,limits=limits);save();guard()
        for treatment,source in clients.items():
            run(treatment+'-Source',[ROOT/'surface/vive','check',source])
            observed=json.loads(run(treatment+'-API',[ROOT/'surface/vive','api',source]));report['apis'][treatment]=observed;save()
            require(exact(observed,expected_api),treatment+': exact wire API differs')
        for treatment,entry,calls,work in cells:
            label=treatment+'-'+entry+'-'+calls;core=work/'program.vive';c=work/'native.c';arity=arities[entry]
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',clients[treatment],'--entry',entry,'--calls',calls,'--output',core]);register(core)
            run(label+'-Core',[tools['vive'],'check',core])
            observed=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',observer,core,work/'inputs.json']))
            require(len(observed)==6,label+': incomplete Reference batch')
            for literal,actual in zip(grouped[entry],observed):
                report['reference'].append(dict(treatment=treatment,entry=entry,calls=calls,id=literal['id'],inputs=literal['inputs'],observed=actual));save()
                require(actual['id']==literal['id'] and exact({k:actual[k] for k in literal['expected']},literal['expected']),label+': literal Reference tuple differs')
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_arithmetic_run']))
            params=(r'uint64_t\s+\w+\s*,\s*'*arity)+r'uint64_t\s*\*\s*\w+'
            require(re.search(r'bool\s+vive_arithmetic_run\s*\(\s*'+params+r'\s*\)\s*\{',c.read_text()),label+': actual native prototype differs');register(c)
            report['cells'].append(dict(treatment=treatment,entry=entry,calls=calls,arity=arity,core=str(core),core_sha256=sha(core),c=str(c),c_sha256=sha(c)));save()
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-DVIVE_ARITHMETIC_ARITY='+str(arity),'-I',ROOT/'core/runtime',c,HOST,'-o',binary]);register(binary)
                for literal in grouped[entry]:
                    actual=json.loads(run(label+'-O'+opt+'-'+literal['id'],[binary,*literal['inputs']]))
                    report['native'].append(dict(treatment=treatment,entry=entry,calls=calls,opt=opt,id=literal['id'],inputs=literal['inputs'],observed=actual));save()
                    require(exact(actual,literal['native']),label+': literal Native bool/fullword/raw sentinel differs')
        require((len(report['commands']),len(report['reference']),len(report['native']),len(report['cells']),len(owned))==(76,24,48,4,8),'incomplete numeric scalar-match matrix')
        require(all(row['exit']==0 for row in report['commands']),'unexpected child status');guard()
        report.update(status='passed',counts=dict(commands=76,exit0=76,Source_checks=2,API_queries=2,reference_commands=4,reference=24,native=48,cells=4,executables=8,histories=6));code=0
    except (Exception,KeyboardInterrupt) as error:report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            for path in owned:
                if path.is_file():
                    require(path.resolve().is_relative_to(out) and not path.is_symlink(),'owned ELF cleanup boundary differs')
                    s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
        else:report['retained_outputs']=[str(p) for p in owned if p.exists()]
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
