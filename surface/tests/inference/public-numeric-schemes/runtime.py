"""Frozen public Source schemes, executed only through concrete scalar clients."""
import argparse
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
ROOT=HERE.parents[3]
ARITHMETIC=HERE.parent/'private-numeric-generics/arithmetic'


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode=True
arithmetic=load('_public_scheme_arithmetic',ARITHMETIC/'runtime.py')
require,sha,exact,word=arithmetic.require,arithmetic.sha,arithmetic.exact,arithmetic.word
SENTINEL,CANARIES=arithmetic.SENTINEL,arithmetic.CANARIES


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
        require(SENTINEL==18446744073709551614 and CANARIES==[1234605616436508552,9833440827789222417],'existing scalar observer frame changed')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system C compiler required outside repository outputs')
        tools={name:ROOT/'core/.lake/build/bin'/name for name in ('vive','surfaceCompiler','nativeC')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        observer=ROOT/'surface/tests/host-ordering/HostReference.lean';host=HERE/'host.c'
        frozen=['sources.py','CASES.json','CONTRACT.md']
        selected=[HERE/name for name in [*frozen,'runtime.py','host.c']]
        selected += [ARITHMETIC/'runtime.py',ARITHMETIC/'host.c',ARITHMETIC.parent/'check.py',observer,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in frozen:
            rel=(HERE/name).relative_to(ROOT).as_posix()
            require((HERE/name).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen scheme packet differs: '+name)
        require(host.read_bytes()==(ARITHMETIC/'host.c').read_bytes(),'reused arithmetic host bytes differ')
        cases=json.loads((HERE/'CASES.json').read_text());require(cases['schema']=='public-numeric-source-schemes-forecast-1','wrong scheme packet')
        require(cases['treatments']==['candidate','concrete-control'],'exact two treatments required')
        rows=[];grouped={}
        for raw in cases['rows']:
            expected=dict(ok=raw['expected']['ok'],words=[word(v) for v in raw['expected']['words']],elements_held=raw['expected']['elements_held'])
            inputs=[word(v) for v in raw['inputs']]
            require(type(expected['ok']) is bool and expected['elements_held']==0 and len(expected['words'])==int(expected['ok']),'literal scalar publication differs')
            require(raw['root'] in ('client_a','client_b') and len(inputs) in (1,2),'concrete client/arity differs')
            row=dict(id=raw['id'],root=raw['root'],entry=raw['entry'],inputs=inputs,expected=expected,
                     native=dict(ok=expected['ok'],words=expected['words'],raw_words=expected['words'] if expected['ok'] else [SENTINEL]))
            rows.append(row);grouped.setdefault((row['root'],row['entry']),[]).append(row)
        require(len(rows)==len({r['id'] for r in rows})==8 and sum(r['expected']['ok'] for r in rows)==7 and len(grouped)==6,'eight histories/seven successes/six concrete entries required')
        arities={key:len(rs[0]['inputs']) for key,rs in grouped.items()}
        require(all(len(r['inputs'])==arities[key] for key,rs in grouped.items() for r in rs),'entry input arities disagree')
        recipe=load('_public_scheme_sources',HERE/'sources.py');clients={};cells=[];materialized={}
        for treatment in cases['treatments']:
            directory=out/treatment;recipe.materialize(directory,treatment=treatment,root='main')
            clients[treatment]={root:directory/(root+'.vive') for root in ('client_a','client_b')}
            report['apis'][treatment]={}
            materialized[treatment]={p.name:dict(path=str(p),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(directory.glob('*.vive'))}
            for (root,entry),literals in grouped.items():
                for calls in ('inline','shared'):
                    work=directory/root/entry/calls;work.mkdir(parents=True)
                    tape=[dict(id=r['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in r['inputs']]) for r in literals]
                    (work/'inputs.json').write_text(json.dumps(tape)+'\n');cells.append((treatment,root,entry,calls,work))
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
            guard();start=time.monotonic();command=list(map(str,argv));row=dict(label=label,argv=command,cwd=str(ROOT/'core'),expected_exit=0)
            with subprocess.Popen(command,cwd=ROOT/'core',env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                try:stdout,stderr=child.communicate(timeout=600)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    os.killpg(child.pid,signal.SIGKILL);stdout,stderr=child.communicate();row['timeout_or_interrupt']=type(error).__name__
                row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
            report['commands'].append(row);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save()
            require(not row.get('timeout_or_interrupt') and row['exit']==0,label+': actual child exit '+str(row['exit']));guard();return stdout
        limits=['Eight frozen histories repeat across two treatments/two call modes/O0O2;32Reference/64native are observations, not new histories.',
            'Only concrete client_a/client_b exports are executed; no public generic native ABI or scheme native entry is granted.',
            'Client full APIs compare candidate/control per frozen contract; standalone library scheme APIs intentionally differ and are separate Source controls.',
            'Main six-instance/request/context/freshness/preflight/entry-refusal metadata belongs to separate Source gates, not this runtime observation.',
            'Boolfalse input is not executionfalse; one adjust arithmetic trap must preserve raw sentinel; canaries cover only the explicit scalar observer frame.',
            'No actor/effect/order/lifecycle/package/archive/cache/performance/token/native theorem or clean-room SDK association is claimed.']
        counts=dict(commands=216,exit0=216,Source_checks=4,client_API_queries=4,reference_commands=24,reference=32,native=64,cells=24,executables=48,histories=8)
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,
                  frozen_cases=cases,decoded_literals=rows,materialized_sources=materialized,client_API_relation='candidate == concrete-control for each root',
                  calls=['inline','shared'],optimizations=['0','2'],sentinel=SENTINEL,canaries=CANARIES,
                  host_reuse='byte-identical private-numeric-generics/arithmetic/host.c; no new independent observer',
                  native_prototypes={'1':'bool vive_arithmetic_run(uint64_t,uint64_t*)','2':'bool vive_arithmetic_run(uint64_t,uint64_t,uint64_t*)'},
                  expected_counts=counts,limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,limits=limits);save();guard()
        for treatment,roots in clients.items():
            for root,source in roots.items():
                run(treatment+'-'+root+'-Source',[ROOT/'surface/vive','check',source])
                api=json.loads(run(treatment+'-'+root+'-API',[ROOT/'surface/vive','api',source]));report['apis'][treatment][root]=api;save()
                for (owner,entry),arity in arities.items():
                    if owner==root:
                        fn=api['functions'][entry];require(len(fn['parameters'])==arity and isinstance(fn['result'],str) and not fn.get('surface_only') and not fn.get('type_parameters'),'client export is not a concrete scalar signature')
                if treatment=='concrete-control':require(exact(api,report['apis']['candidate'][root]),root+': candidate/control client APIs differ')
        for treatment,root,entry,calls,work in cells:
            label=treatment+'-'+root+'-'+entry+'-'+calls;core=work/'program.vive';c=work/'native.c';arity=arities[root,entry];literals=grouped[root,entry]
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',clients[treatment][root],'--entry',entry,'--calls',calls,'--output',core]);register(core)
            run(label+'-Core',[tools['vive'],'check',core])
            observed=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',observer,core,work/'inputs.json']))
            require(len(observed)==len(literals),label+': incomplete Reference batch')
            for literal,actual in zip(literals,observed):
                report['reference'].append(dict(treatment=treatment,root=root,entry=entry,calls=calls,id=literal['id'],inputs=literal['inputs'],observed=actual));save()
                require(actual['id']==literal['id'] and exact({k:actual[k] for k in literal['expected']},literal['expected']),label+': frozen Reference publication differs')
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_arithmetic_run']))
            params=(r'uint64_t\s+\w+\s*,\s*'*arity)+r'uint64_t\s*\*\s*\w+'
            require(re.search(r'bool\s+vive_arithmetic_run\s*\(\s*'+params+r'\s*\)\s*\{',c.read_text()),label+': actual native prototype differs');register(c)
            report['cells'].append(dict(treatment=treatment,root=root,entry=entry,calls=calls,arity=arity,core=str(core),core_sha256=sha(core),c=str(c),c_sha256=sha(c)));save()
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-DVIVE_ARITHMETIC_ARITY='+str(arity),'-I',ROOT/'core/runtime',c,host,'-o',binary]);register(binary)
                for literal in literals:
                    actual=json.loads(run(label+'-O'+opt+'-'+literal['id'],[binary,*literal['inputs']]))
                    report['native'].append(dict(treatment=treatment,root=root,entry=entry,calls=calls,opt=opt,id=literal['id'],inputs=literal['inputs'],observed=actual));save()
                    require(exact(actual,literal['native']),label+': frozen native status/fullword/raw sentinel differs')
        require((len(report['commands']),len(report['reference']),len(report['native']),len(report['cells']),len(owned))==(216,32,64,24,48),'incomplete public scheme matrix')
        require(all(x['exit']==0 for x in report['commands']),'unexpected child status');guard();report.update(status='passed',counts=counts);code=0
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
