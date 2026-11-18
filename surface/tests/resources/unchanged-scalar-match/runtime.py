"""Two Source contexts for unchanged scalar joins and finite Result publication.
Live-duty and post-settlement cases reuse one pure provider/host, no event actor.
"""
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
ROOT=HERE.parents[3]
BASE=HERE.parent/'finalizer-owned-results'
sys.dont_write_bytecode=True
_spec=importlib.util.spec_from_file_location('_unchanged_scalar_finalizer',BASE/'check.py')
_helpers=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(_helpers)
require,sha,exact=_helpers.require,_helpers.sha,_helpers.exact
SENTINELS,CANARIES=_helpers.SENTINELS,_helpers.CANARIES
FROZEN=['candidate.vive','control.vive','CASES.json','DESIGN.md','ORIGINS.json',
        'after-settlement-candidate.vive','after-settlement-control.vive','AFTER-SETTLEMENT-CASES.json']
CONTEXTS={'live':('CASES.json','unchanged-live-duty-scalar-match-1'),
          'after-settlement':('AFTER-SETTLEMENT-CASES.json','zero-duty-post-settlement-scalar-match-1')}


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
        require(all(re.fullmatch('[0-9a-f]{40}',value) for value in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system C compiler required outside repository outputs')
        tools={name:ROOT/'core/.lake/build/bin'/name for name in ('vive','surfaceCompiler','nativeC','declarations')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        observer=ROOT/'surface/tests/host-ordering/HostReference.lean'
        contexts={context:json.loads((HERE/file).read_text()) for context,(file,_) in CONTEXTS.items()}
        origins=json.loads((HERE/'ORIGINS.json').read_text())
        for context,(_,schema) in CONTEXTS.items():
            cases=contexts[context]
            require(cases['schema']==schema and set(cases['treatments'])=={'candidate','control'},context+': wrong unchanged scalar match packet')
            require(cases['entry']==cases['api_entry']=='run' and cases['provider']=='surface/tests/resources/finalizer-owned-results/provider.vive',context+': exact entry/provider contract required')
        provider_source=ROOT/contexts['live']['provider'];host=BASE/'host.c'
        selected=[HERE/name for name in [*FROZEN,'runtime.py']]
        selected += [BASE/'check.py',observer,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        for origin in origins['references'].values():selected.append(ROOT/origin['path'])
        selected=list(dict.fromkeys(selected));blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in FROZEN:
            rel=(HERE/name).relative_to(ROOT).as_posix()
            require((HERE/name).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen unchanged scalar match packet differs: '+name)
        for name,identity in origins['references'].items():
            path=ROOT/identity['path'];rel=identity['path']
            require(sha(path)==identity['sha256'] and blobs[rel]==identity['git_blob'],'unchanged real provider/host/control origin differs: '+name)
            require(path.read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'origin bytes differ from frozen packet tree: '+name)
        require(SENTINELS==[987654321,123456789] and CANARIES==[1234605616436508552,72340172838076673,9833440827789222417],'qualified two-output native frame differs')
        expected_apis={}
        for context,cases in contexts.items():
            require(cases['api_literal']['domains']=={'Gate':[0,1],'Done':[0,0],'Code':[0,63]},context+': three exact selected public domains required')
            require(cases['api_literal']['functions']=={'run':{'parameters':[['gate','Gate']],'result':{'Result':['Done','Code']}}},context+': one input/two physical Result outputs required')
            rows=cases['rows']
            expected_ids=(['direct-live-duty-success','direct-live-duty-trap'] if context=='live' else ['settled-owner-match-success','settled-owner-post-join-trap'])
            require([row['id'] for row in rows]==expected_ids and [row['inputs'] for row in rows]==[[0],[1]],context+': two exact input recipes required')
            for row in rows:
                reference,native=row['expected'],row['native']
                require(type(reference['ok']) is bool and type(native['ok']) is bool and reference['elements_held']==0,'literal bool/Reference-held0 required')
                require(reference['ok']==native['ok'] and reference['words']==native['words'],'independent publication literals disagree')
                require(native['raw_words']==(reference['words'] if reference['ok'] else SENTINELS) and len(native['raw_words'])==2 and len(reference['words'])==(2 if reference['ok'] else 0),'exact two-output raw publication/sentinels differ')
            require([row['expected'] for row in rows]==[{'ok':True,'words':[0,0],'elements_held':0},{'ok':False,'words':[],'elements_held':0}],context+': frozen literal outcomes differ')
            expected_api=dict(cases['api_literal'])
            expected_api['fingerprint']=hashlib.sha256(json.dumps(cases['api_literal'],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
            expected_apis[context]=expected_api
        provider=out/'provider.vive';provider.write_bytes(provider_source.read_bytes())
        clients={};cells=[]
        for context,cases in contexts.items():
            for treatment,file in cases['treatments'].items():
                directory=out/context/treatment;directory.mkdir(parents=True)
                source=directory/'source.vive';source.write_bytes((HERE/file).read_bytes());clients[(context,treatment)]=source
                for calls in ('inline','shared'):
                    work=directory/calls;work.mkdir()
                    (work/'inputs.json').write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=value) for value in row['inputs']]) for row in cases['rows']])+'\n')
                    cells.append((context,treatment,calls,work))
        immutable=[*tools.values(),*selected,*[p for p in out.rglob('*') if p.is_file()]]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in immutable}
        identities={str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in immutable}
        guarded=['core','surface/compiler','surface/tools','surface/vive',*blobs]
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def register(path):
            stat=path.stat();stats[str(path)]=(stat.st_dev,stat.st_ino,stat.st_size,stat.st_mtime_ns)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded),'guarded tracked source changed')
            for path,identity in stats.items():
                stat=Path(path).stat();require((stat.st_dev,stat.st_ino,stat.st_size,stat.st_mtime_ns)==identity,'tool/input changed: '+path)
        def run(label,argv):
            guard();command=list(map(str,argv));start=time.monotonic();row=dict(label=label,argv=command,cwd=str(ROOT/'core'),expected_exit=0)
            with subprocess.Popen(command,cwd=ROOT/'core',env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                try:stdout,stderr=child.communicate(timeout=600)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    try:os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    stdout,stderr=child.communicate();row['timeout_or_interrupt']=type(error).__name__
                row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
            report['commands'].append(row);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save()
            require(not row.get('timeout_or_interrupt') and row['exit']==0,label+': actual child exit '+str(row['exit']));guard();return stdout
        limits=[limit for cases in contexts.values() for limit in cases['limits']]+[
          'Two literal input recipes Gate0/Gate1 occur in two distinct Source contexts: live duty and after settlement. Four contextual cases repeat across treatments/modes/O0O2, yielding16Reference/32native observations; no inflated independent-history count.',
          'Each selected API has one public Gate input and Result[Done,Code] with two physical scalar outputs; actual C prototype and complete status/words/raw sentinels are observed.',
          'The exact finalizer-owned-results provider and host are reused, with three unchanged canaries and two false sentinels. No native lifecycle event actor is linked.',
          'After-settlement Gate1 reaches a Tiny(selected) trap after the scalar join. Core occupancy/Reference held0 may expose stale cleanup; native scalar publication does not measure finalizer count/order.',
          'Actual producer/finalizer Source identity and provider input/output masks remain unchanged; shared physical carriers imply no nominal equivalence.',
          'No new pending/multiple/retained/scoped duty permission, owning ABI, general custody/native proof, performance or whole-agent gains. Tool-source guards are cooperative provenance, not clean-room attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,
                  frozen_contexts=contexts,origins=origins,expected_apis=expected_apis,provider=str(provider),host_reuse='byte-identical finalizer-owned-results/host.c/provider.vive; no new actor',
                  calls=['inline','shared'],optimizations=['0','2'],reference_cwd=str(ROOT/'core'),sentinels=SENTINELS,canaries=CANARIES,
                  native_prototype='bool vive_fin_run(uint64_t,uint64_t *,uint64_t *)',
                  expected_counts=dict(commands=91,exit0=91,Source_checks=4,API_queries=4,Reference_commands=8,Reference=16,native=32,cells=8,executables=16,Source_contexts=2,literal_input_recipes=2,contextual_cases=4),limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,limits=limits);save();guard()
        options=['--entry','run','--core-query','compiled','--lake',args.lake,'--core-library',provider]
        run('provider-Core',[tools['vive'],'check',provider])
        before=json.loads(run('provider-before',[tools['declarations'],'--snapshot',provider]))
        for (context,treatment),source in clients.items():
            label=context+'-'+treatment
            run(label+'-Source',[ROOT/'surface/vive','check',source,*options])
            observed=json.loads(run(label+'-API',[ROOT/'surface/vive','api',source,*options]));report['apis'][context+'/'+treatment]=observed;save()
            require(exact(observed,expected_apis[context]),label+': exact selected API differs')
        for context,treatment,calls,work in cells:
            rows=contexts[context]['rows']
            label=context+'-'+treatment+'-'+calls;core=work/'program.vive';c=work/'native.c'
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',clients[(context,treatment)],*options,'--calls',calls,'--output',core]);register(core)
            run(label+'-Core',[tools['vive'],'check',core])
            observed=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',observer,core,work/'inputs.json']))
            require(len(observed)==len(rows),label+': incomplete Reference batch')
            for literal,actual in zip(rows,observed):
                report['reference'].append(dict(context=context,treatment=treatment,calls=calls,id=literal['id'],inputs=literal['inputs'],observed=actual));save()
                require(actual['id']==literal['id'] and exact({k:actual[k] for k in literal['expected']},literal['expected']),label+': entire Reference publication/held0 tuple differs')
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_fin_run']))
            require(re.search(r'bool\s+vive_fin_run\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',c.read_text()),label+': actual one-input/two-output Result prototype differs');register(c)
            report['cells'].append(dict(context=context,treatment=treatment,calls=calls,core=str(core),core_sha256=sha(core),c=str(c),c_sha256=sha(c)));save()
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-I',ROOT/'core/runtime',c,host,'-o',binary]);register(binary)
                for literal in rows:
                    actual=json.loads(run(label+'-O'+opt+'-'+literal['id'],[binary,*literal['inputs']]))
                    report['native'].append(dict(context=context,treatment=treatment,calls=calls,opt=opt,id=literal['id'],inputs=literal['inputs'],observed=actual));save()
                    require(exact(actual,literal['native']),label+': entire native status/full words/raw sentinels differ')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',provider]))),'provider declarations/mappings changed during qualification')
        require((len(report['commands']),len(report['reference']),len(report['native']),len(report['cells']),len(owned))==(91,16,32,8,16),'incomplete unchanged scalar join matrix')
        require(all(row['exit']==0 for row in report['commands']),'unexpected child exit');guard()
        report.update(status='passed',counts=dict(commands=91,exit0=91,Source_checks=4,API_queries=4,Reference_commands=8,Reference=16,native=32,cells=8,executables=16,Source_contexts=2,literal_input_recipes=2,contextual_cases=4));code=0
    except (Exception,KeyboardInterrupt) as error:report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            try:
                for path in owned:
                    require(path.is_file() and path.resolve().is_relative_to(out) and not path.is_symlink(),'owned ELF cleanup boundary differs')
                    stat=path.stat();report['retired'].append(dict(path=str(path),bytes=stat.st_size,allocated=stat.st_blocks*512,sha256=sha(path)));path.unlink()
                report['retired_absent']=all(not path.exists() for path in owned)
                require(len(report['retired'])==16 and report['retired_absent'],'sixteen owned executables must retire')
            except Exception as error:report.update(status='failed',retirement_failure=str(error));code=1
        if report['status']!='passed':report['retained_outputs']=[str(path) for path in owned if path.exists()]
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
