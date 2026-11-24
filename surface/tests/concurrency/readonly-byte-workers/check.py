"""Replay eight immutable-byte task contexts with full backing and phase observations."""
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
REFERENCE = ROOT / 'surface/tests/libraries/byte-stores/Reference.lean'


def require(value, message):
    if not value: raise ValueError(message)


def transport(text):
    """Record and check this fixture's forwarded incoming immutable descriptor."""
    def exit_names(spelling, formals):
        # Source.Signature.Exit.tokens: '=' inherits LIVE inputs, then appends
        # explicit results. Initially vacant outputs are not inherited.
        fields = spelling.split()
        if fields == ['-']: return []
        inherited = [name for name, optional, _ in formals if not optional] if fields[:1] == ['='] else []
        fields = fields[1:] if fields[:1] == ['='] else fields
        explicit = [field.partition(':') for field in fields]
        mentioned = inherited + [name for name, _, _ in explicit]
        require(len(mentioned)==len(set(mentioned)) and all(name in {n for n,_,_ in formals} for name in mentioned), 'invalid Core exit slot list')
        return inherited + [name for name, _, kind in explicit if kind != 'vacant']
    procedures, active, sites = {}, None, []
    for raw in text.splitlines():
        line = raw.strip()
        header = re.fullmatch(r'(?:private )?proc (\w+) in (.+?) ok (.*?) err (.*)',line)
        if header:
            name, formals, ok, err = header.groups()
            formals = re.findall(r'(\w+)(\?)?:(\w+)',formals)
            active = name; procedures[name] = dict(header=line,formals=formals,ok=exit_names(ok,formals),err=exit_names(err,formals))
        if line.startswith('parallel '): sites.append((active,line))
    require(len(sites)==1,'expected one actual Core parallel site')
    parent, line = sites[0]; reads = []
    for call in line[len('parallel '):].split(' -> ',1)[0].split(' | '):
        name, *actuals = call.split(); procedure = procedures[name]
        byte_slots = [(i,n) for i,(n,optional,k) in enumerate(procedure['formals']) if k=='bytes']
        require(len(byte_slots)==1,'worker must retain one typed bytes argument')
        i, slot = byte_slots[0]
        require(slot in procedure['ok'] and slot in procedure['err'],'worker descriptor not retained on both exits')
        reads.append(dict(worker=name,header=procedure['header'],byte_formal=slot,byte_actual=actuals[i],scalar_actuals=[actuals[j] for j,(_,optional,k) in enumerate(procedure['formals']) if k=='word' and not optional],call=call))
    incoming = [n for n,_,kind in procedures[parent]['formals'] if kind=='bytes']
    require(len(reads)==2 and len(incoming)==1 and all(r['byte_actual']==incoming[0] for r in reads),'task readers must forward the same incoming descriptor')
    require(all(incoming[0] in procedures[parent][edge] for edge in ('ok','err')),'parent descriptor not retained')
    require(set(reads[0]['scalar_actuals']).isdisjoint(reads[1]['scalar_actuals']),'scalar captures must use distinct places')
    return dict(parent_header=procedures[parent]['header'],parallel=line,readers=reads,classification='Actual emitted Core structure only; no general alias/race proof')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--packet-revision', required=True)
    parser.add_argument('--revision', required=True); parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--cc', default='cc'); args = parser.parse_args()
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], native=[], products=[], retired=[],
        phase_event_order=['attempts','starts','enters','returns','joins','create_status'],
        limits='Eight manual readonly byte worker contexts use one incoming immutable Bytes descriptor and three scalar inputs. Reference/native check full backing bytes; native additionally observes prefix/suffix canaries and pthread phases separately from public words. Generated Core signatures/capture operands are recorded and checked structurally, not inferred from scores; no general alias/race proof follows. EAGAIN is native-only. No parent edit downgrade, Words/windows/stored views, providers/hosts/owners or wider task graph qualified. No read/helper call counts, performance, general concurrency or native theorem claim.')
    owned = []; exit_code = 1
    def git(*argv): return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT,text=True).strip()
    def save():
        temporary = out/'report.next.json'; temporary.write_text(json.dumps(report,indent=2)+'\n'); temporary.replace(out/'report.json')
    try:
        require(sys.platform.startswith('linux'), 'Linux launch actor required')
        head = git('rev-parse','HEAD'); require(head==git('rev-parse',args.revision), 'HEAD differs from revision')
        cc = shutil.which(args.cc); require(cc and args.lake.is_absolute() and args.lake.is_file(), 'require cc and absolute Lake')
        helper_path = ROOT/'surface/tests/resources/stack-four/check.py'
        spec = importlib.util.spec_from_file_location('joined_control_guard',helper_path)
        h = importlib.util.module_from_spec(spec); spec.loader.exec_module(h)
        identity, guarded, stat = h.identity,h.guarded_identity,h.stat_identity
        packet_revision = git('rev-parse',args.packet_revision)
        pins = [(packet_revision,HERE/name) for name in ('source.vive','CASES.json')]+[('ea5b0d87a',helper_path),('5266a965c',REFERENCE)]
        for revision,path in pins:
            require(path.read_bytes()==subprocess.check_output(['git','show',revision+':'+str(path.relative_to(ROOT))],cwd=ROOT),'frozen input changed: '+str(path))
        packet = json.loads((HERE/'CASES.json').read_text()); cases = packet['cases']; denied = packet['native_only_controls']
        require(len(cases)==8 and len(denied)==1 and packet['public_physical']['input_C_arguments']==5 and packet['public_physical']['result_words']==2, 'frozen cohort/arity changed')
        require(packet['classification']['new_manual_readonly_byte_worker_contexts']==8 and packet['logical_parameters']==[dict(name='input',type='Bytes',mode='view'),dict(name='n',type='Index'),dict(name='m',type='Index'),dict(name='guard',type='Index')], 'manual cohort/parameter contracts changed')
        canaries = packet['native_backing_canaries']; require(canaries['prefix']==[161,162] and canaries['suffix']==[177,178], 'host canary contract changed')
        require(all(c['bytes_before']==c['expected']['bytes_after'] for c in cases+denied), 'readonly byte oracle changed')
        roots, modules, sdk = h.lean_project_closure(reader=REFERENCE, core=CORE)
        native_dependencies = h.lean_native_dependencies(modules, core=CORE)
        paths = [ROOT/p for p in git('ls-files','surface/compiler','surface/tools').splitlines() if p.endswith('.py')]
        paths += [p for _,p in pins]+[HERE/'host.c',HERE/'check.py',REFERENCE,ROOT/'surface/vive',CORE/'lean-toolchain',ACTOR/'linux_launch_actor.c',ACTOR/'linux_launch_actor.h',ACTOR/'linux_thread_refusal.h']
        paths += [v['source'] for v in modules.values()]+list((CORE/'runtime').glob('*.h'))+native_dependencies
        require(not git('status','--porcelain','--untracked-files=no','--','core',*paths),'guarded sources must be clean')
        for path in (HERE/'host.c',HERE/'check.py'):
            require(path.read_bytes()==subprocess.check_output(['git','show',head+':'+str(path.relative_to(ROOT))],cwd=ROOT),'receiver must be committed before execution')
        inputs = {str(p):guarded(p) for p in sorted(set(paths))}; artifacts = {n:guarded(v['artifact']) for n,v in modules.items()}
        tools = {n:CORE/'.lake/build/bin'/n for n in ('vive','nativeC','declarations')}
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
        report['api'] = json.loads(run('source-api',[ROOT/'surface/vive','api',source,'--entry','run']))
        fn = report['api']['functions']['run']
        require(fn['parameters']==[[p['name'],p['type']] for p in packet['logical_parameters']] and fn.get('access')=={'input':'view'} and fn['result']==packet['result'] and fn['effects']==packet['effects'],'public readonly-byte signature or spawn authority changed')
        for calls in ('inline','shared'):
            work = out/calls; work.mkdir(); program = work/'program.vive'; library = work/'sdk'; pointer = work/'pointer.c'
            options = [source,'--entry','run','--calls',calls]
            run(calls+'-emit',[ROOT/'surface/vive','emit-core-export',*options,'--output',program]); inputs[str(program)] = guarded(program)
            report.setdefault('core_readonly_transport',[]).append(dict(calls=calls,**transport(program.read_text())))
            run(calls+'-Core',[tools['vive'],'check',program])
            tape = work/'inputs.json'; tape.write_text(json.dumps([dict(id=c['id'],bytes=c['bytes_before'],inputs=c['inputs'],mutable=False) for c in cases])+'\n'); inputs[str(tape)] = guarded(tape)
            observed = json.loads(run(calls+'-Reference',[args.lake,'env','lean','--run',REFERENCE,program,'surface_export',tape]))
            require(len(observed)==8,'Reference omitted rows')
            for case,row in zip(cases,observed):
                expected = case['expected']; require((row['id'],row['ok'],row['words'],row['elements_held'],row['bytes'],row['memory_count'])==(case['id'],expected['native_ok'],expected['words'],expected['reference_elements_held'],expected['bytes_after'],1),'Reference status/words/held/full backing differ')
            report['reference'].extend(dict(calls=calls,observed=r) for r in observed)
            owned.append(library/'libvive.so')
            run(calls+'-SDK',[ROOT/'surface/vive','build-lib',*options,'--opt','2','--output',library])
            pointer.write_text(run(calls+'-pointer-export',[tools['nativeC'],'export',program,'surface_export','vive_pointer'])); inputs[str(pointer)] = guarded(pointer)
            header = (library/'vive_entry.h').read_text(); signature = re.search(r'struct\s+\w+\s+vive_entry\s*\(([^;]*)\)\s*;',header)
            require(signature is not None, 'actual SDK signature absent'); formals = [p.strip() for p in signature[1].split(',')]
            require(len(formals)==5 and re.fullmatch(r'(?:const\s+uint8_t|uint8_t\s+const)\s*\*\s*\w+',formals[0]) and re.fullmatch(r'size_t\s+\w+',formals[1]) and all(re.fullmatch(r'uint64_t\s+\w+',p) for p in formals[2:]), 'actual readonly Bytes/scalar SDK ABI changed')
            for path in library.rglob('*'):
                if path.is_file(): inputs[str(path)] = guarded(path)
            report['products'].append(dict(calls=calls,pointer=identity(pointer),sdk={str(p.relative_to(library)):identity(p) for p in library.rglob('*') if p.is_file()})); save()
            for abi,flags in (('pointer',[pointer,'-I',CORE/'runtime']),('value_root',['-DVALUE_ROOT','-I',library,'-L',library,'-Wl,-rpath,'+str(library),'-lvive'])):
                binary = work/abi; owned.append(binary)
                run(calls+'-'+abi+'-cc',[tools['cc'],'-std=c11','-O2','-pthread','-Wl,--export-dynamic','-I',ACTOR,ACTOR/'linux_launch_actor.c',HERE/'host.c',*flags,'-ldl','-o',binary])
                trials = [(case,'admit') for case in cases]+[(case,'refuse') for case in denied]
                for case,policy in trials:
                    expected=case['expected']; started=int(policy=='admit')
                    counters=[1,started,started,started,started,0 if started else errno.EAGAIN]
                    actual=json.loads(run(calls+'-'+abi+'-'+case['id'],[binary,policy,bytes(case['bytes_before']).hex(),*case['inputs']]))
                    wanted=dict(ok=expected['native_ok'],raw_words=expected[abi+'_words'],bytes=expected['bytes_after'],canaries=dict(prefix=canaries['prefix'],suffix=canaries['suffix']),phase_events=counters)
                    require(actual==wanted,'native status/full backing/canary/phase mismatch: '+case['id'])
                    report['native'].append(dict(calls=calls,abi=abi,id=case['id'],policy=policy,observed=actual,public_result=dict(ok=actual['ok'],words=actual['raw_words']),phase_events=actual['phase_events'],binary=identity(binary))); save()
        require(len(report['reference'])==16 and len(report['native'])==36, 'incomplete readonly-byte worker matrix')
        guard(); report.update(inputs_after={p:identity(Path(p)) for p in inputs},tools_after={n:identity(p) for n,p in tools.items()},lean_artifacts_after={n:identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][p]['sha256']==v['sha256'] for p,v in inputs.items()),'input bytes changed')
        require(all(report['tools_after'][n]['sha256']==v['sha256'] for n,v in before.items()),'tool bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256']==v['sha256'] for n,v in artifacts.items()),'Lean bytes changed')
        report.update(status='passed',counts=dict(new_manual_readonly_byte_worker_contexts=len(cases),reference=len(report['reference']),native=len(report['native']),native_armed_refusal=sum(r['policy']=='refuse' for r in report['native']),native_actual_EAGAIN=sum(r['phase_events'][-1]==errno.EAGAIN for r in report['native'])),command_exits={str(code):sum(r['exit']==code for r in report['commands']) for code in {r['exit'] for r in report['commands']}}); exit_code=0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf=stream.read(4)==b'\x7fELF'
            if elf:
                row=dict(path=str(path),**identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out/'actual.exit').write_text(str(exit_code)+'\n')
    print('Eight readonly-byte worker contexts: '+report['status']); return exit_code


if __name__=='__main__':
    raise SystemExit(main())
