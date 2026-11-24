"""Replay eight readonly Words task contexts and two real EAGAIN controls."""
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
REFERENCE = ROOT / 'surface/tests/libraries/word-spans/SpanReference.lean'


def require(value, message):
    if not value: raise ValueError(message)


def word(value):
    if type(value) is str and re.fullmatch(r'0|[1-9][0-9]*',value): value = int(value)
    require(type(value) is int and 0 <= value < 2**64, 'expected exact unsigned64 integer or canonical decimal string')
    return value


def transport(text):
    """Inspect this fixed two-stage bridge and status routing, not runtime slots."""
    procs, active = {}, None
    for raw in text.splitlines():
        line=raw.strip(); header=re.fullmatch(r'(?:private )?proc (\w+) in (.+?) ok (.*?) err (.*)',line)
        if header:
            name,formals,ok,err=header.groups(); active=name; formals=re.findall(r'(\w+)(\?)?:(\w+)',formals)
            def exits(s):
                fields=s.split(); return [n for n,o,_ in formals if not o]+fields[1:] if fields[:1]==['='] else [] if fields==['-'] else fields
            procs[name]=dict(header=line,formals=formals,ok=exits(ok),err=exits(err),lines=[])
        elif active and line and line!='end': procs[active]['lines'].append(line)
        if line=='end': active=None
    def blocks(proc):
        result={}; current='entry'
        for line in proc['lines']:
            if line.endswith(':'):
                current=line[:-1]
                result[current]=[]
            else: result.setdefault(current,[]).append(line)
        return result
    def fallthrough(blocks, label):
        labels=list(blocks)
        following=labels.index(label)+1
        return labels[following] if following<len(labels) else None
    def spans(proc): return [n for n,_,kind in proc['formals'] if kind=='span']
    def retained(proc): return all(n in proc[e] for n in spans(proc) for e in ('ok','err'))
    dispatchers=[(n,p,line) for n,p in procs.items() for line in p['lines'] if line.startswith('parallel ')]
    require(len(dispatchers)==1,'expected one real parallel dispatcher'); inner_name,inner,parallel=dispatchers[0]
    roots=spans(inner); require(len(roots)==2 and retained(inner),'dispatcher needs two retained incoming spans')
    arms,labels=parallel[9:].split(' -> '); readers=[]
    for call in arms.split(' | '):
        target,*args=call.split(); proc=procs[target]
        require(len(args)==3 and [k for _,_,k in proc['formals']]==['span','word','word'] and retained(proc),'reader signature changed')
        readers.append(dict(header=proc['header'],call=call,span=args[0],scalar=args[1],output=args[2]))
    require([r['span'] for r in readers]==roots and len({r['scalar'] for r in readers})==2,'reader spans/scalars must be distinct')
    ib=blocks(inner); outputs=[n for n,o,_ in inner['formals'] if o]; require(len(outputs)==3 and all(n in inner['ok'] and n not in inner['err'] for n in outputs),'status/read output vacancy changed')
    for code,(label,missing) in enumerate(zip(labels.split(),[[],outputs[2:],outputs[1:2],outputs[1:],outputs[1:]])):
        require(ib[label]==[*(f'set {n} 0' for n in missing),f'set {outputs[0]} {code}','return ok'],'dispatcher status/normalization changed')
    outers=[(n,p,line) for n,p in procs.items() for line in p['lines'] if line.startswith('call '+inner_name+' ')]
    require(len(outers)==1,'expected ordinary outer-to-inner call'); outer_name,outer,call=outers[0]
    root,=spans(outer); require(retained(outer),'outer root must be retained')
    opens=[line.split() for line in outer['lines'] if line.startswith('span.open ')]
    require(len(opens)==2 and opens[0][1]!=opens[1][1] and all(o[2]==root and o[3]=='0' for o in opens) and opens[0][4]==opens[1][4],'outer needs two distinct whole-root child views')
    call_args,edges=call.split(' -> '); args=call_args.split()[2:]; children=[o[1] for o in opens]
    require(args==children+[n for n,_,kind in outer['formals'] if kind=='word'] and 'span.len '+opens[0][4]+' '+root in outer['lines'],'inner must receive distinct children and ordered word captures/results')
    require(all(n in outer['ok'] and n not in outer['err'] for n,o,_ in outer['formals'] if o),'outer outputs must be vacant on err')
    ob=blocks(outer); selected,failed=edges.split()
    require(all(len(o)==7 and o[5]=='else' for o in opens),'span openings must have explicit refusal targets')
    unopened,only_left=(o[6] for o in opens)
    drop_right,drop_left=('drop '+children[1],'drop '+children[0])
    require(ob[unopened]==['return err'] and ob[only_left]==[drop_left] and fallthrough(ob,only_left)==unopened,
            'span opening refusal must clean up only acquired children')
    require(ob[selected]==[drop_right,drop_left,'return ok'],'outer success cleanup differs')
    shared_cleanup=ob[failed]==[drop_right] and fallthrough(ob,failed)==only_left
    require(shared_cleanup or ob[failed]==[drop_right,drop_left,'return err'],'outer ordinary refusal cleanup differs')
    parent=procs['surface_export']; pb=blocks(parent); calls=[line for line in parent['lines'] if line.startswith('call '+outer_name+' ')]
    require(len(calls)==1 and retained(parent),'expected retained parent bridge call'); actuals,edges=calls[0].split(' -> '); actuals=actuals.split()[2:]; done,failed=edges.split()
    require(actuals[0] in spans(parent) and len(actuals)==6 and actuals[1]!=actuals[2],'parent root/scalar captures differ')
    status,left,right=actuals[3:]; gate=re.fullmatch(r'eq '+status+r' 0 -> (\w+) (\w+)',pb[done][0]); require(gate is not None,'status0 must gate Source values'); both,other=gate.groups()
    gate4=re.fullmatch(r'eq '+status+r' 4 -> (\w+) (\w+)',pb[other][0])
    result=[n for n,o,_ in parent['formals'] if o]; launch=['set '+result[0]+' 1','set '+result[1]+' 0']
    if gate4:
        unstarted,trapped=gate4.groups()
        require(pb[trapped][-1]==pb[failed][-1] and pb[trapped][-1].startswith('jump '),'nonzero failures must reach common outer trap')
        require(len(pb[unstarted])==3 and pb[unstarted][:2]==launch and pb[unstarted][-1].startswith('jump '),'status4 must publish only Launch0')
        require(all(line.startswith(('set '+status+' 0','set '+left+' 0','set '+right+' 0','drop '+left,'drop '+right,'jump ')) for block in (failed,trapped) for line in pb[block]),'failure blocks must not interpret worker values')
    else:
        unstarted=fallthrough(pb,other)
        require(pb[other]==['eq '+status+' 4 else '+failed] and pb[failed]==['return err'],'status4 must fall through and other failures must trap')
        require(pb.get(unstarted)==launch+['return ok'],'status4 must publish only Launch0')
    return dict(dispatch_header=inner['header'],parallel=parallel,readers=readers,outer_header=outer['header'],opens=[' '.join(o) for o in opens],inner_call=call,parent_call=calls[0],status_zero=both,status_four=unstarted,classification='Emitted structural checks only; private values/drop/read counts unobserved')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--packet-revision', required=True)
    parser.add_argument('--revision', required=True); parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--cc', default='cc'); args = parser.parse_args()
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], native=[], products=[], retired=[],
        phase_event_order=['attempts','starts','enters','returns','joins','create_status'],
        reference_word_backing_poststate='UNOBSERVED: SpanReference reports public words/held/byte regions, not word backing. Native full backing/canaries are independently observed.',
        limits='Eight manual Words cases and two native-only EAGAIN controls use one immutable root through the two-stage span frame. Full uint64 canonical transport is exact; no prelaunch element narrowing. Core bridge/control structure and pthread phases are separate from public scores; no private word/drop/read count or general alias/race proof. Reference backing poststate remains UNOBSERVED. No wider views/owners/providers, general concurrency, ABI/performance or native theorem claim.')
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
        pins = [(packet_revision,HERE/name) for name in ('source.vive','CASES.json')]+[('ea5b0d87a',helper_path)]
        for revision,path in pins:
            require(path.read_bytes()==subprocess.check_output(['git','show',revision+':'+str(path.relative_to(ROOT))],cwd=ROOT),'frozen input changed: '+str(path))
        packet = json.loads((HERE/'CASES.json').read_text()); cases = packet['cases']; denied = packet['native_only_controls']
        require(len(cases)==8 and len(denied)==2 and packet['public_physical']['input_C_arguments']==5 and packet['public_physical']['result_words']==2, 'frozen cohort/arity changed')
        require(packet['origins']['new_manual_Words_contexts']==8 and packet['logical_parameters']==[dict(name='input',type='Words',mode='view'),dict(name='n',type='Index'),dict(name='m',type='Index'),dict(name='guard',type='Index')], 'manual cohort/parameter contracts changed')
        canaries = packet['native_backing_canaries']; require(canaries['prefix']==[987654301,987654302] and canaries['suffix']==[987654303,987654304], 'host canary contract changed')
        def normalized(c):
            expected=dict(c['expected']); expected.update({k:[word(v) for v in expected[k]] for k in ('words','pointer_words','value_root_words','native_root_after')})
            return dict(c,root=[word(v) for v in c['root']],inputs=[word(v) for v in c['inputs']],expected=expected)
        cases,denied=[normalized(c) for c in cases],[normalized(c) for c in denied]
        require(all(c['root']==c['expected']['native_root_after'] and len(c['inputs'])==3 and len(c['root'])<=64 for c in cases+denied), 'readonly word oracle changed')
        roots, modules, sdk = h.lean_project_closure(reader=REFERENCE,core=CORE)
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
        require(fn['parameters']==[[p['name'],p['type']] for p in packet['logical_parameters']] and fn.get('access')=={'input':'view'} and fn['result']==packet['result'] and fn['effects']==packet['effects'],'public readonly-word signature or spawn authority changed')
        for calls in ('inline','shared'):
            work = out/calls; work.mkdir(); program = work/'program.vive'; library = work/'sdk'; pointer = work/'pointer.c'
            options = [source,'--entry','run','--calls',calls]
            run(calls+'-emit',[ROOT/'surface/vive','emit-core-export',*options,'--output',program]); inputs[str(program)] = guarded(program)
            report.setdefault('core_readonly_transport',[]).append(dict(calls=calls,**transport(program.read_text())))
            run(calls+'-Core',[tools['vive'],'check',program])
            tape = work/'inputs.json'; tape.write_text(json.dumps([dict(id=c['id'],procedure='surface_export',backing=[*canaries['prefix'],*c['root'],*canaries['suffix']],begin=2,end=2+len(c['root']),inputs=c['inputs']) for c in cases])+'\n'); inputs[str(tape)] = guarded(tape)
            observed = json.loads(run(calls+'-Reference',[args.lake,'env','lean','--run',REFERENCE,program,tape]))
            require(len(observed)==8,'Reference omitted rows')
            for case,row in zip(cases,observed):
                expected = case['expected']; require((row['id'],row['ok'],row['words'],row['elements_held'],row['byte_regions'])==(case['id'],expected['native_ok'],expected['words'],expected['reference_elements_held'],[]),'Reference status/words/held/byte regions differ')
            report['reference'].extend(dict(calls=calls,observed=r) for r in observed)
            owned.append(library/'libvive.so')
            run(calls+'-SDK',[ROOT/'surface/vive','build-lib',*options,'--opt','2','--output',library])
            pointer.write_text(run(calls+'-pointer-export',[tools['nativeC'],'export',program,'surface_export','vive_pointer'])); inputs[str(pointer)] = guarded(pointer)
            header = (library/'vive_entry.h').read_text(); signature = re.search(r'struct\s+\w+\s+vive_entry\s*\(([^;]*)\)\s*;',header)
            require(signature is not None, 'actual SDK signature absent'); formals = [p.strip() for p in signature[1].split(',')]
            require(len(formals)==5 and re.fullmatch(r'(?:const\s+uint64_t|uint64_t\s+const)\s*\*\s*\w+',formals[0]) and re.fullmatch(r'size_t\s+\w+',formals[1]) and all(re.fullmatch(r'uint64_t\s+\w+',p) for p in formals[2:]), 'actual readonly Words/scalar SDK ABI changed')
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
                    actual=json.loads(run(calls+'-'+abi+'-'+case['id'],[binary,policy,*case['inputs'],len(case['root']),*case['root']]))
                    wanted=dict(ok=expected['native_ok'],raw_words=expected[abi+'_words'],backing=[*canaries['prefix'],*expected['native_root_after'],*canaries['suffix']],canaries=True,phase_events=counters)
                    require(actual==wanted,'native status/full backing/canary/phase mismatch: '+case['id'])
                    report['native'].append(dict(calls=calls,abi=abi,id=case['id'],policy=policy,observed=actual,public_result=dict(ok=actual['ok'],words=actual['raw_words']),phase_events=actual['phase_events'],binary=identity(binary))); save()
        require(len(report['reference'])==16 and len(report['native'])==40, 'incomplete Words worker matrix')
        guard(); report.update(inputs_after={p:identity(Path(p)) for p in inputs},tools_after={n:identity(p) for n,p in tools.items()},lean_artifacts_after={n:identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][p]['sha256']==v['sha256'] for p,v in inputs.items()),'input bytes changed')
        require(all(report['tools_after'][n]['sha256']==v['sha256'] for n,v in before.items()),'tool bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256']==v['sha256'] for n,v in artifacts.items()),'Lean bytes changed')
        report.update(status='passed',counts=dict(new_manual_Words_contexts=len(cases),reference=len(report['reference']),native=len(report['native']),native_armed_refusal=sum(r['policy']=='refuse' for r in report['native']),native_actual_EAGAIN=sum(r['phase_events'][-1]==errno.EAGAIN for r in report['native'])),command_exits={str(code):sum(r['exit']==code for r in report['commands']) for code in {r['exit'] for r in report['commands']}}); exit_code=0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf=stream.read(4)==b'\x7fELF'
            if elf:
                row=dict(path=str(path),**identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out/'actual.exit').write_text(str(exit_code)+'\n')
    print('Eight Words worker contexts plus two native refusal controls: '+report['status']); return exit_code


if __name__=='__main__':
    raise SystemExit(main())
