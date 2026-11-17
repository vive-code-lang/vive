"""Eight frozen private returned-call contexts through two five-input entries."""
import argparse
import _ctypes
import ctypes as c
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
HELPER = ROOT/'surface/tests/modules/optional-owning-consumers/check.py'
spec = importlib.util.spec_from_file_location('envelope_runtime_helpers',HELPER)
h = importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
require,load,sha,exact,U,Guarded,CANARIES = h.require,h.load,h.sha,h.exact,h.U,h.Guarded,h.CANARIES
PROVIDER = h.PROVIDER
PACKET = 'ee5ac2d4eb2f47df33bf429aef7579fbe01bac6e'


def prototype(path):
    match = re.search(r'(?m)^\s*bool\s+vive_result\s*\(([^)]*)\)\s*\{',path.read_text())
    require(match is not None,'missing bool five-input/two-output wrapper')
    args = [x.strip() for x in match.group(1).split(',')]
    kinds = [r'uint64_t\s+[A-Za-z_]\w*']*5+[r'uint64_t\s*\*\s*[A-Za-z_]\w*']*2
    require(len(args)==7 and all(re.fullmatch(k,a) for k,a in zip(kinds,args)),'actual Result ABI differs')
    return match.group(0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source'):parser.add_argument('--'+name,required=True)
    args = parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve()!=Path('/tmp') and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp child required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],reference=[],native=[],prototypes={},closed_libraries=[],retired=[])
    owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'Linux native libraries required')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source)),'full source/tool commits required')
        require(git('rev-parse','HEAD')==args.revision and git('cat-file','-t',args.tools_source)=='commit','source/tool pin differs')
        require(all(p.is_absolute() and p.is_file() and os.access(p,os.X_OK) for p in (args.lake,args.cc)),'absolute prebuilt Lake/system CC required')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ('surfaceCompiler','vive','nativeC','declarations')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        reference=ROOT/'surface/tests/host-ordering/HostReference.lean'
        tracked=[Path(__file__).resolve(),HELPER,HERE/'sources.py',HERE/'CASES.json',HERE/'ORIGINS.json',ROOT/'surface/tests/modules/private-envelope-returns/sources.py',ROOT/'surface/tests/modules/private-envelope-returns/CASES.json',ROOT/'surface/tests/modules/private-envelope-returns/NEIGHBORS.json',PROVIDER,
                 PROVIDER.with_name('owners.vive'),reference,ROOT/'surface/vive',ROOT/'core/lean-toolchain',
                 ROOT/'core/std/btree_set.vive',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for path in tracked:
            relative=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+relative],cwd=ROOT),'input differs from Git: '+relative)
            blobs[relative]=git('rev-parse',args.revision+':'+relative)
        packet_revision=git('rev-parse',PACKET)
        for name in ('sources.py','CASES.json','ORIGINS.json'):
            relative=(HERE/name).relative_to(ROOT).as_posix()
            require((HERE/name).read_bytes()==subprocess.check_output(['git','show',packet_revision+':'+relative],cwd=ROOT),'frozen packet differs: '+name)
        origins=json.loads((HERE/'ORIGINS.json').read_text())
        for relative,digest in origins['inputs'].items():require(sha(ROOT/relative)==digest,'unchanged original source/provider differs: '+relative)
        stats={};identities={}
        def register(path):
            s=path.stat();stats[str(path)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        for path in [*tools.values(),*tracked]:
            register(path);identities[str(path)]=dict(sha256=sha(path),stat=stats[str(path)])
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/tools','surface/vive',*blobs),'guarded source changed')
            for path,identity in stats.items():
                s=Path(path).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==identity,'tool/input changed: '+path)
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
        def run(label,argv):
            guard();command=list(map(str,argv));started=time.monotonic()
            try:
                result=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                record=dict(label=label,argv=command,expected=0,exit=result.returncode,stdout=result.stdout,stderr=result.stderr,seconds=time.monotonic()-started)
            except subprocess.TimeoutExpired as error:
                decoded=lambda v:v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True
                report['commands'].append(dict(label=label,argv=command,expected=0,exit=None,status='timeout',stdout=decoded(error.stdout),stderr=decoded(error.stderr)))
                save();raise
            report['commands'].append(record);save()
            (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
            require(result.returncode==0,label+': unexpected exit '+str(result.returncode));guard();return result.stdout
        packet=json.loads((HERE/'CASES.json').read_text());rows=packet['rows']
        require(len(rows)==len({row['id'] for row in rows})==8,'eight unique literal contexts required')
        require(packet['input_order']==['mode','number','leaf_gate','wrapper_gate','caller_gate'],'input order differs')
        for row in rows:
            require(len(row['inputs'])==5 and all(type(v) is int and 0<=v<2**64 for v in row['inputs']),'five unsigned64 inputs required')
            expected=row['expected_native'];reference_expected=row['expected_reference']
            require(type(expected['ok']) is bool and len(expected['words'])==(2 if expected['ok'] else 0),'two-word Result/trap shape differs')
            require(exact({k:expected[k] for k in ('ok','words')},{k:reference_expected[k] for k in ('ok','words')}) and reference_expected['elements_held']==0,'literal lanes disagree')
            require(expected['raw_words']==(expected['words'] if expected['ok'] else [65261,65261]),'literal raw words/sentinels differ')
        require(packet['entries']==['receive_direct','receive_chain'],'two frozen scalar entries required')
        sources=load('private_envelope_returned_call_sources',HERE/'sources.py');cells=[]
        for treatment in ('control','candidate'):
            directory=out/'graphs'/treatment;directory.mkdir(parents=True)
            source=directory/'tickets.vive';source.write_text(sources.source(ROOT,treatment));register(source)
            for entry in packet['entries']:
                for calls in ('inline','shared'):
                    work=out/'cells'/treatment/entry/calls;work.mkdir(parents=True)
                    tape=work/'inputs.json';tape.write_text(json.dumps([dict(id=r['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in r['inputs']]) for r in rows])+'\n');register(tape)
                    cells.append(dict(id=treatment+'-'+entry+'-'+calls,source=str(source),entry=entry,calls=calls,work=str(work),tape=str(tape),source_sha256=sha(source)))
        limits=['Eight contexts reuse three normal/four guard stimuli plus one additive wrapper guard; entries/treatments/calls/options repeat them, not sixteen independent histories. Depth/recursion controls remain Source-only outside runtime.','Reference observes full Result words/held0; native observes bool/two words/raw65261 sentinels/canaries, not terminal counts or helper entry.','Private helper/private nominal only; no public facade, actor, inferred output, new ABI, representation, native proof or cost claim.','Prebuilt source association and selected guards are not a fresh build/SDK attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=packet_revision,input_blobs=blobs,inputs=identities,cells=cells,literal_rows=rows,
                  expected_counts=dict(cells=8,reference=64,native=128,libraries=16,commands=50),canaries=CANARIES,limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=packet_revision,input_blobs=blobs,inputs=identities,limits=limits,native_finalizer_calls=None,helper_entry_observed=False)
        options=['--core-library',PROVIDER,'--core-query','compiled','--lake',args.lake]
        query=[ROOT/'surface/vive','core-api',PROVIDER,'--select','issue','--select','settle','--core-query','compiled','--lake',args.lake]
        before=json.loads(run('provider-before',query));report['provider_before']=before;save()
        for cell in cells:
            label=cell['id'];work=Path(cell['work']);core=work/'program.vive';module=work/'native.c'
            run(label+'-Surface',[ROOT/'surface/vive','emit-core-export',cell['source'],'--entry',cell['entry'],'--calls',cell['calls'],*options,'--output',core]);register(core)
            run(label+'-Core',[tools['vive'],'check',core])
            observed=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reference,core,cell['tape']]))
            require(len(observed)==8 and {o['id'] for o in observed}=={r['id'] for r in rows},'Reference row IDs differ')
            by_id={o['id']:o for o in observed}
            for row in rows:
                actual=by_id[row['id']];report['reference'].append(dict(cell=label,id=row['id'],observed=actual));save()
                require(exact({k:actual[k] for k in ('ok','words','elements_held')},row['expected_reference']),label+': Reference full words differ')
            module.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_result']));register(module)
            report['prototypes'][label]=prototype(module);save()
            for opt in ('0','2'):
                library_path=work/('native-O'+opt+'.so');owned.append(library_path)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-shared','-fPIC','-I',ROOT/'core/runtime',module,'-o',library_path]);register(library_path)
                library=c.CDLL(str(library_path));fn=None
                try:
                    fn=library.vive_result;fn.argtypes=[U]*5+[c.POINTER(U)]*2;fn.restype=c.c_bool
                    for row in rows:
                        guard();report['active_native']=dict(cell=label,opt=opt,id=row['id']);save()
                        outputs=[Guarded(CANARIES[0],65261,CANARIES[1]) for _ in range(2)]
                        pointers=[c.cast(c.byref(o,Guarded.value.offset),c.POINTER(U)) for o in outputs]
                        ok=bool(fn(*row['inputs'],*pointers));values=[int(o.value) for o in outputs]
                        guards=[[int(o.before),int(o.after)] for o in outputs]
                        actual=dict(ok=ok,words=values if ok else [],raw_words=values)
                        report['native'].append(dict(cell=label,opt=opt,id=row['id'],observed=actual,output_guards=guards));save()
                        require(exact(actual,row['expected_native']) and guards==[list(CANARIES)]*2,label+': native words/sentinels/canaries differ');guard()
                finally:
                    fn=None;_ctypes.dlclose(library._handle);library._handle=0
                    report['closed_libraries'].append(str(library_path));save()
        after=json.loads(run('provider-after',query));report['provider_after']=after;save()
        require(exact(before,after),'actual provider query changed')
        require((len(report['commands']),len(report['reference']),len(report['native']),len(owned),len(report['closed_libraries']))==(50,64,128,16,16),'incomplete matrix')
        guard();report.update(status='passed',active_native=None,counts=plan['expected_counts']);code=0
    except KeyboardInterrupt:report.update(status='interrupted',failure='KeyboardInterrupt');code=130
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for path in owned:
                if path.is_file():
                    s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
