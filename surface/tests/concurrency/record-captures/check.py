"""Replay eight copied record-capture contexts distributed over two entries."""
import argparse
import errno
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
ACTOR = CORE / 'bench/concurrency'
REFERENCE = ROOT / 'surface/tests/host-ordering/HostReference.lean'


def require(value, message):
    if not value: raise ValueError(message)


def capture_structure(text):
    """Inspect physical capture places without claiming their runtime contents."""
    procedures, sites, active, definitions = {}, [], None, {}
    for raw in text.splitlines():
        line = raw.strip()
        header = re.fullmatch(r'(?:private )?proc (\w+) in (.+?) ok (.*?) err (.*)',line)
        if header:
            name, params, ok, err = header.groups(); active = name; definitions = {}
            formals = re.findall(r'(\w+)(\?)?:(\w+)',params)
            def exits(spelling):
                fields = spelling.split()
                return ([n for n,optional,_ in formals if not optional]+fields[1:] if fields[:1]==['='] else [] if fields==['-'] else fields)
            procedures[name] = dict(header=line,formals=formals,ok=exits(ok),err=exits(err))
        assigned = re.fullmatch(r'set (\w+) (\w+)',line)
        if assigned: definitions[assigned[1]] = line
        if line.startswith('parallel '): sites.append((active,line,dict(definitions)))
    require(len(sites)==1,'expected one actual Core parallel site')
    parent,line,definitions = sites[0]; arms = []
    parent_slots = {name for name,_,_ in procedures[parent]['formals']}
    for call in line[len('parallel '):].split(' -> ',1)[0].split(' | '):
        name,*actuals = call.split(); proc = procedures[name]; formals = proc['formals']
        require(len(formals)==len(actuals)==7 and all(kind=='word' for _,_,kind in formals) and [bool(optional) for _,optional,_ in formals]==[False]*4+[True]*3,'expected Frame3+scalar1 inputs and vacant Frame3 outputs')
        require(all(n in proc['ok'] and n not in proc['err'] for n,_,_ in formals[4:]),'worker output vacancy differs from success-only publication')
        captures = actuals[:4]
        require(len(set(captures))==4 and all(n in definitions and n not in parent_slots for n in captures),'captures need fresh local snapshot definitions')
        require(definitions[captures[3]]=='set '+captures[3]+' 1','scalar control snapshot must be literal1')
        arms.append(dict(worker=name,header=proc['header'],call=call,capture_slots=captures,snapshot_definitions=[definitions[n] for n in captures],result_slots=actuals[4:]))
    require(len(arms)==2 and set(arms[0]['capture_slots']).isdisjoint(arms[1]['capture_slots']),'opposite arms must have disjoint fresh record/scalar captures')
    return dict(parent=parent,parallel=line,arms=arms,classification='Actual Core capture structure only; private word contents UNOBSERVED')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--packet-revision', required=True)
    parser.add_argument('--revision', required=True); parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--cc', default='cc'); args = parser.parse_args()
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], native=[], products=[], retired=[],
        phase_event_order=['attempts','starts','enters','returns','joins','create_status'],
        limits='Eight manual record-capture contexts are distributed across same/distinct entries, not repeated eight per entry. Per-arm Core record/scalar snapshot structure is checked separately from public weighted values and original-record preservation. Private Frame input/output words remain UNOBSERVED values, not a raw transport or ABI proof. Every ordinary row requires an admitted child launch/join; EAGAIN is native-only attempt/nojoin. Five public scalar inputs and two Result words remain unchanged. No outcome/owner/view captures, record loans, providers/hosts, wider task graph, performance or native theorem claim.')
    owned = []; exit_code = 1
    def git(*argv): return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT,text=True).strip()
    def save():
        temporary = out/'report.next.json'; temporary.write_text(json.dumps(report,indent=2)+'\n'); temporary.replace(out/'report.json')
    try:
        require(sys.platform.startswith('linux'), 'Linux launch actor required')
        head = git('rev-parse','HEAD'); require(head==git('rev-parse',args.revision), 'HEAD differs from revision')
        cc = shutil.which(args.cc); require(cc and args.lake.is_absolute() and args.lake.is_file(), 'require cc and absolute Lake')
        helper_path = ROOT/'surface/tests/resources/stack-four/check.py'
        packet_revision = git('rev-parse',args.packet_revision)
        pins = [(packet_revision,HERE/name) for name in ('source.vive','CASES.json')]
        pins.extend([('958ffc817', REFERENCE), ('ea5b0d87a', helper_path)])
        for revision,path in pins:
            require(path.read_bytes()==subprocess.check_output(['git','show',revision+':'+str(path.relative_to(ROOT))],cwd=ROOT),'frozen input changed: '+str(path))
        spec = importlib.util.spec_from_file_location('joined_control_guard',helper_path)
        h = importlib.util.module_from_spec(spec); spec.loader.exec_module(h)
        identity, guarded, stat = h.identity,h.guarded_identity,h.stat_identity
        packet = json.loads((HERE/'CASES.json').read_text()); cases = packet['cases']; denied = packet['native_only_controls']
        require(len(cases)==8 and len(denied)==1 and packet['public_physical']['input_words']==5 and packet['public_physical']['result_words']==2, 'frozen cohort/arity changed')
        require(packet['classification']['new_manual_record_capture_contexts']==8 and packet['entries']==['same','distinct'] and packet['parameters']==[['n','Work'],['m','Work'],['front','Bool'],['back','Bool'],['guard','Work']], 'manual cohort/parameter contracts changed')
        report['worker_flat_words'] = dict(status='UNOBSERVED', forecast_width=3, reason='Manual nested-record flattening forecasts only; public scores do not expose every internal task word or prove an ABI.', forecasts={c['id']:c['worker_record_forecast'] for c in cases})
        roots, modules, sdk = h.lean_project_closure(reader=REFERENCE, core=CORE)
        native_dependencies = h.lean_native_dependencies(modules, core=CORE)
        paths = [ROOT/p for p in git('ls-files','surface/compiler','surface/tools').splitlines() if p.endswith('.py')]
        paths += [p for _,p in pins]+[HERE/'host.c',HERE/'check.py',ROOT/'surface/vive',CORE/'lean-toolchain',ACTOR/'linux_launch_actor.c',ACTOR/'linux_launch_actor.h',ACTOR/'linux_thread_refusal.h']
        paths += [v['source'] for v in modules.values()]+list((CORE/'runtime').glob('*.h'))+native_dependencies
        require(not git('status','--porcelain','--untracked-files=no','--','core',*paths),'guarded sources must be clean')
        for path in (HERE/'host.c',HERE/'check.py'):
            require(path.read_bytes()==subprocess.check_output(['git','show',head+':'+str(path.relative_to(ROOT))],cwd=ROOT),'receiver must be committed before execution')
        inputs = {str(p):guarded(p) for p in sorted(set(paths))}; artifacts = {n:guarded(v['artifact']) for n,v in modules.items()}
        tools = {n:CORE/'.lake/build/bin'/n for n in ('surfaceCompiler','vive','nativeC','declarations')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=Path(cc),python=Path(sys.executable).resolve())
        before = {n:dict(path=str(p),**guarded(p)) for n,p in tools.items()}
        report.update(revision=head,packet_revision=packet_revision,core_tree=git('rev-parse','HEAD:core'),packet=packet,inputs=inputs,tools_before=before,
            freezes=[dict(revision=r,path=str(p.relative_to(ROOT))) for r,p in pins],build_provenance='UNKNOWN prebuilt Core executable association; no receiver rebuild/repair',
            lean_closure=dict(roots=roots,modules={n:dict(source=str(v['source']),imports=v['imports']) for n,v in modules.items()},artifacts_before=artifacts,sdk_boundaries=sdk))
        env = dict(os.environ,CC=cc,LC_ALL='C',PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
        def guard():
            require(git('rev-parse','HEAD')==head,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core'),'Core source changed')
            require(all(stat(Path(p))==v['stat'] for p,v in inputs.items()),'input changed')
            require(all(stat(tools[n])==v['stat'] for n,v in before.items()),'tool changed')
            require(all(stat(modules[n]['artifact'])==v['stat'] for n,v in artifacts.items()),'Lean artifact changed')
        def run(label,argv):
            guard(); result = subprocess.run(list(map(str,argv)),cwd=CORE,env=env,capture_output=True,text=True,timeout=600)
            report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit=result.returncode,stdout=result.stdout,stderr=result.stderr)); save()
            require(result.returncode==0,label+': unexpected exit '+str(result.returncode)); guard(); return result.stdout
        source = HERE/'source.vive'
        run('source-check',[ROOT/'surface/vive','check',source])
        report['api'] = {}
        for entry in packet['entries']:
            selected = [c for c in cases if c['entry']==entry]; refused = [c for c in denied if c['entry']==entry]
            report['api'][entry] = json.loads(run(entry+'-source-api',[ROOT/'surface/vive','api',source,'--entry',entry]))
            fn = report['api'][entry]['functions'][entry]
            require(fn['parameters']==packet['parameters'] and fn['result']==packet['result'] and fn['effects']==packet['effects'],'public Bool/scalar signature or spawn authority changed')
            for calls in ('inline','shared'):
                work = out/entry/calls; work.mkdir(parents=True); program = work/'program.vive'; library = work/'sdk'; pointer = work/'pointer.c'
                options = [source,'--entry',entry,'--calls',calls]
                run(entry+'-'+calls+'-emit',[ROOT/'surface/vive','emit-core-export',*options,'--output',program]); inputs[str(program)] = guarded(program)
                report.setdefault('core_capture_structure',[]).append(dict(entry=entry,calls=calls,**capture_structure(program.read_text())))
                run(entry+'-'+calls+'-Core',[tools['vive'],'check',program])
                tape = work/'inputs.json'; tape.write_text(json.dumps([dict(id=c['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in c['inputs']]) for c in selected])+'\n'); inputs[str(tape)] = guarded(tape)
                observed = json.loads(run(entry+'-'+calls+'-Reference',[args.lake,'env','lean','--run',REFERENCE,program,tape]))
                require(len(observed)==len(selected),'Reference omitted rows')
                for case,row in zip(selected,observed):
                    expected = case['expected']; require((row['id'],row['ok'],row['words'],row['elements_held'])==(case['id'],expected['native_ok'],expected['words'],expected['reference_elements_held']),'Reference status/words/held differ')
                report['reference'].extend(dict(entry=entry,calls=calls,observed=r) for r in observed)
                owned.append(library/'libvive.so')
                run(entry+'-'+calls+'-SDK',[ROOT/'surface/vive','build-lib',*options,'--opt','2','--output',library])
                pointer.write_text(run(entry+'-'+calls+'-pointer-export',[tools['nativeC'],'export',program,'surface_export','vive_pointer'])); inputs[str(pointer)] = guarded(pointer)
                header = (library/'vive_entry.h').read_text(); signature = re.search(r'struct\s+\w+\s+vive_entry\s*\(([^;]*)\)\s*;',header)
                require(signature is not None and len(signature[1].split(','))==5 and all(re.fullmatch(r'\s*uint64_t\s+\w+\s*',p) for p in signature[1].split(',')), 'actual five-word SDK signature changed')
                for path in library.rglob('*'):
                    if path.is_file(): inputs[str(path)] = guarded(path)
                report['products'].append(dict(entry=entry,calls=calls,pointer=identity(pointer),sdk={str(p.relative_to(library)):identity(p) for p in library.rglob('*') if p.is_file()})); save()
                for abi,flags in (('pointer',[pointer,'-I',CORE/'runtime']),('value_root',['-DVALUE_ROOT','-I',library,'-L',library,'-Wl,-rpath,'+str(library),'-lvive'])):
                    binary = work/abi; owned.append(binary)
                    run(entry+'-'+calls+'-'+abi+'-cc',[tools['cc'],'-std=c11','-O2','-pthread','-Wl,--export-dynamic','-I',ACTOR,ACTOR/'linux_launch_actor.c',HERE/'host.c',*flags,'-ldl','-o',binary])
                    trials = [(case,'admit') for case in selected]+[(case,'refuse') for case in refused]
                    for case,policy in trials:
                        expected=case['expected']; started=int(policy=='admit')
                        counters=[1,started,started,started,started,0 if started else errno.EAGAIN]
                        actual=list(map(int,run(entry+'-'+calls+'-'+abi+'-'+case['id'],[binary,policy,*case['inputs']]).split()))
                        words=expected[abi+'_words']; wanted=[int(expected['native_ok']),*words,*counters]
                        require(actual==wanted,'native status/publication/pthread observation mismatch: '+case['id'])
                        report['native'].append(dict(entry=entry,calls=calls,abi=abi,id=case['id'],policy=policy,observed=actual,public_result=dict(ok=bool(actual[0]),words=actual[1:3]),phase_events=actual[3:],binary=identity(binary))); save()
        require(len(report['reference'])==16 and len(report['native'])==36, 'incomplete distributed record-capture matrix')
        guard(); report.update(inputs_after={p:identity(Path(p)) for p in inputs},tools_after={n:identity(p) for n,p in tools.items()},lean_artifacts_after={n:identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][p]['sha256']==v['sha256'] for p,v in inputs.items()),'input bytes changed')
        require(all(report['tools_after'][n]['sha256']==v['sha256'] for n,v in before.items()),'tool bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256']==v['sha256'] for n,v in artifacts.items()),'Lean bytes changed')
        report.update(status='passed',counts=dict(new_manual_record_capture_contexts=len(cases),entries=len(packet['entries']),reference=len(report['reference']),native=len(report['native']),native_armed_refusal=sum(r['policy']=='refuse' for r in report['native']),native_actual_EAGAIN=sum(r['observed'][-1]==errno.EAGAIN for r in report['native'])),command_exits={str(code):sum(r['exit']==code for r in report['commands']) for code in {r['exit'] for r in report['commands']}}); exit_code=0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf=stream.read(4)==b'\x7fELF'
            if elf:
                row=dict(path=str(path),**identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out/'actual.exit').write_text(str(exit_code)+'\n')
    print('Eight copied-record capture contexts across two entries: '+report['status']); return exit_code


if __name__=='__main__':
    raise SystemExit(main())
