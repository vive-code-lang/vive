"""Finite Source/Core/scripted and real-file buffered-writer controls."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'
REFERENCE=ROOT/'surface/tests/host-ordering/HostReference.lean'


def require(value,message):
    if not value: raise ValueError(message)


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module


def replace_dirty_body(source,body):
    marker='Ok(dirty) => {';start=source.index(marker)+len(marker);end=start;depth=1
    while depth:
        if source[end]=='{':depth+=1
        if source[end]=='}':depth-=1
        end+=1
    return source[:start]+'\n'+body+'\n'+source[end-1:]


def expected_native(case,wire):
    if 'actions' in case:
        e=case['expected']
        actor=dict(writer_identity='W17',handle=17,fd=-1,final_live=False,phase='Dead',queue=[],file_observed=True,
            sink=e['sink'],discarded=e['discarded'],events=e['events'],states=e['states'],
            state_identities=e['state_identities'],state_liveness=e['state_liveness'],terminal_count=1,
            counts=e['counts'],actual_write_requests=e['actual_write_requests'],actual_write_results=e['actual_write_results'])
    elif 'actor' in case['expected']:
        actor=dict(case['expected']['actor'],actual_write_requests=[],actual_write_results=[])
    else:
        e=case['expected'];states=e['states'];writes=sum(event.startswith('write:') for event in e['events'])
        actor=dict(writer_identity='W17',handle=17,fd=-1,final_live=False,phase='Dead',queue=[],file_observed=True,
            sink=e['sink'],discarded=e['discarded'],events=e['events'],states=states,
            state_identities=[17]*len(states),state_liveness=[True]*(len(states)-1)+[False],terminal_count=1,
            actual_write_requests=[case['bytes'] for _ in range(writes)],actual_write_results=[2]*writes,
            counts=dict(open_attempts=1,writer_opens=1,write_attempts=writes,writes=writes,close_attempts=1,closes=1,
                        queue_calls=1,flush_calls=len(case['flush_results']),observer_opens=1,observer_closes=1))
    return dict(ok=wire['ok'],words=wire['words'],raw_words=wire['words'] if wire['ok'] else [987654321],actor=actor)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--lake',required=True,type=Path)
    parser.add_argument('--cc',default='cc');parser.add_argument('--acquisition',action='store_true',help='Include four separately frozen acquisition/queue-refusal histories');parser.add_argument('--prefix',action='store_true',help='Include four known-prefix histories and acquisition controls');args=parser.parse_args()
    if args.prefix:args.acquisition=True
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='running',commands=[],reference=[],model_state=[],model_faults=[],native=[],refusals=[],mutants=[],retired=[],
        limits='Original eight writer histories plus separately selected additive cohorts, repeated across inline/shared and pointer-native O0/O2. Scripted Reference observes public score/custody only, not file data/events. Native separately observes actual files, queue, identity, events and close counts. Refusal is injected before write; terminal errors after actual close. Real short/zero/error write and actual close failure are unsupported fatal adapter outcomes. Open/queue refusal and additive Report arms are unrun. No SDK, general writer/arbitrary-or-uncertain-progress/durability/async/native theorem or performance/token claim.')
    owned=[];exit_code=1
    def git(*argv):return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT,text=True).strip()
    def save():
        temp=out/'report.next.json';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')
    try:
        require(sys.platform.startswith('linux'),'Linux descriptor observer required')
        head=git('rev-parse','HEAD');require(head==git('rev-parse',args.revision),'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(),'absolute pinned Lake required')
        cc=shutil.which(args.cc);require(cc,'C compiler required')
        h=load('writer_guard',ROOT/'surface/tests/resources/stack-four/check.py')
        model=load('writer_model',HERE/'model.py')
        packet=json.loads((HERE/'CASES.json').read_text());cases=packet['rows']
        wire=json.loads((HERE/'WIRE.json').read_text());wires=wire['rows']
        require(len(cases)==len(wires)==8 and [r['id'] for r in cases]==[r['id'] for r in wires],'frozen cohorts differ')
        require(packet['common']==dict(writer_identity='W17',initial_sink=[],open_result='Ok',queue_result='Ok',clean_pending=[],final_live=False,terminal_count=1),'common history changed')
        for name,revision in (('CASES.json','e35357b31'),('CONTRACT.md','e35357b31'),('interface.vive','e35357b31'),('WIRE.json','469980c2b'),('program.vive','b8d0febd3'),('provider.vive','b8d0febd3'),('model.py','b8d0febd3')):
            require((HERE/name).read_bytes()==subprocess.check_output(['git','show',revision+':'+str((HERE/name).relative_to(ROOT))],cwd=ROOT),'frozen input changed: '+name)
        if args.acquisition:
            added=HERE/'acquisition'
            for name in ('CASES.json','WIRE.json','CONTRACT.md'):
                require((added/name).read_bytes()==subprocess.check_output(['git','show','1816b106b:'+str((added/name).relative_to(ROOT))],cwd=ROOT),'additive packet changed: '+name)
            more=json.loads((added/'CASES.json').read_text())['rows'];more_wire=json.loads((added/'WIRE.json').read_text())['rows']
            require(len(more)==len(more_wire)==4 and [x['id'] for x in more]==[x['id'] for x in more_wire],'additive cohorts differ')
            require([x['scenario'] for x in more]==list(range(8,12)),'additive actor stimulus indices differ')
            cases=cases+more;wires=wires+more_wire
            report['limits']=report['limits'].replace('Open/queue refusal and additive Report arms are unrun.','Four post-model independent acquisition/queue refusal histories are separate from the eight originals. No acquired identity/file is inferred when open refuses.')
        if args.prefix:
            prefix=HERE/'prefix'
            for name in ('CASES.json','WIRE.json','CONTRACT.md'):
                require((prefix/name).read_bytes()==subprocess.check_output(['git','show','f3e620676:'+str((prefix/name).relative_to(ROOT))],cwd=ROOT),'prefix packet changed: '+name)
            more=json.loads((prefix/'CASES.json').read_text())['rows'];more_wire=json.loads((prefix/'WIRE.json').read_text())['rows']
            require(len(more)==len(more_wire)==4 and [x['id'] for x in more]==[x['id'] for x in more_wire],'prefix cohorts differ')
            cases=cases+more;wires=wires+more_wire;progress=load('writer_prefix_model',prefix/'model.py')
            probe=(prefix/'state-probe.vive').read_text();probe_rows={x['id']:x for x in json.loads((prefix/'state-probe-expectations.json').read_text())['rows']}
            report['limits']+=' Known-prefix cohort uses explicit actual count1 requests, then an adapter stop signal, not OS errno/spontaneous kernel short write. Unknown progress/durability remain unsupported.'
        report['cohort_scope']=dict(original_histories=8,additive_acquisition_histories=4 if args.acquisition else 0,additive_prefix_histories=4 if args.prefix else 0)
        _,modules,sdk=h.lean_project_closure(reader=REFERENCE,core=CORE)
        paths=[ROOT/p for p in git('ls-files','surface/compiler','surface/tools').splitlines() if p.endswith('.py')]
        paths += list(HERE.glob('*.py'))+list(HERE.glob('*.vive'))+list(HERE.glob('*.json'))+[HERE/n for n in ('host.c','writer_actor.c','writer_actor.h')]
        if args.acquisition:paths += [p for p in (HERE/'acquisition').glob('*') if p.is_file()]
        if args.prefix:paths += [p for p in (HERE/'prefix').glob('*') if p.is_file()]
        paths += [REFERENCE,ROOT/'surface/vive',CORE/'lean-toolchain',ROOT/'surface/tests/resources/stack-four/check.py']
        paths += [v['source'] for v in modules.values()]+list((CORE/'runtime').glob('*.h'))
        require(not git('status','--porcelain','--untracked-files=no','--','core',*paths),'guarded sources must be clean')
        inputs={str(p):h.guarded_identity(p) for p in sorted(set(paths))}
        tools={n:CORE/'.lake/build/bin'/n for n in ('vive','nativeC','declarations')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=Path(cc),python=Path(sys.executable).resolve())
        before={n:dict(path=str(p),**h.guarded_identity(p)) for n,p in tools.items()}
        artifacts={n:h.guarded_identity(v['artifact']) for n,v in modules.items()}
        report.update(revision=head,source_freeze='b8d0febd3',logical_freeze='e35357b31',wire_freeze='469980c2b',inputs=inputs,tools_before=before,lean_artifacts_before=artifacts,SDK_import_boundaries=sdk,build_provenance='UNKNOWN prebuilt tool association; receiver performs no rebuild/repair')
        env=dict(os.environ,LC_ALL='C',PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
        def guard():
            require(git('rev-parse','HEAD')==head,'HEAD changed')
            require(all(h.stat_identity(Path(p))==v['stat'] for p,v in inputs.items()),'input changed')
            require(all(h.stat_identity(tools[n])==v['stat'] for n,v in before.items()),'tool changed')
            require(all(h.stat_identity(modules[n]['artifact'])==v['stat'] for n,v in artifacts.items()),'Lean artifact changed')
        def run(label,argv,reject=False):
            guard();r=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,capture_output=True,text=True,timeout=600)
            report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit=r.returncode,stdout=r.stdout,stderr=r.stderr));save()
            require(r.returncode!=0 if reject else r.returncode==0,label+': unexpected exit '+str(r.returncode));guard();return r.stdout
        def emit(label,source,provider,target,mode):
            run(label,[ROOT/'surface/vive','emit-core-export',source,'--entry','run','--calls',mode,'--core-library',provider,'--core-query','compiled','--lake',args.lake,'--output',target]);inputs[str(target)]=h.guarded_identity(target)
        def export(label,program,target):
            target.write_text(run(label,[tools['nativeC'],'export',program,'surface_export','vive_writer_run','--trust-foreign-module',HERE/'provider.vive']));inputs[str(target)]=h.guarded_identity(target)
        def compile_(label,c,binary,opt,extra=()):
            owned.append(binary);run(label,[tools['cc'],'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',CORE/'runtime','-I',HERE,'-include',HERE/'writer_actor.h',*extra,c,HERE/'writer_actor.c',HERE/'host.c','-o',binary])
        source=HERE/'program.vive';provider=HERE/'provider.vive'
        run('source-check',[ROOT/'surface/vive','check',source,'--core-library',provider,'--core-query','compiled','--lake',args.lake])
        report['api']=json.loads(run('source-api',[ROOT/'surface/vive','api',source,'--entry','run','--core-library',provider,'--core-query','compiled','--lake',args.lake]))
        require(report['api']['functions']['run']['parameters']==wire['parameters'] and report['api']['functions']['run']['result']=='Score','public word signature differs')
        run('native-provider-Core',[tools['vive'],'check',provider])
        generated={}
        for mode in ('inline','shared'):
            work=out/mode;work.mkdir();program=work/'program.vive';c=work/'program.c'
            emit(mode+'-source',source,provider,program,mode);run(mode+'-Core',[tools['vive'],'check',program]);export(mode+'-export',program,c);generated[mode]=(program,c)
            run(mode+'-missing-grant',[tools['nativeC'],'export',program,'surface_export','vive_writer_run'],reject=True)
            for i,(case,row) in enumerate(zip(cases,wires)):
                study=work/case['id'];study.mkdir();scripted=study/'provider.vive'
                controls=case['actions'] if 'actions' in case else case['provider'] if 'provider' in case else model.provider_inputs(case);scripted.write_text(progress.source(controls)+'\n'+probe if 'actions' in case else model.source(controls));inputs[str(scripted)]=h.guarded_identity(scripted)
                report.setdefault('scripted_inputs',[]).append(dict(mode=mode,id=case['id'],controls=controls))
                checked=study/'program.vive';emit(mode+'-'+case['id']+'-scripted-source',source,scripted,checked,mode)
                run(mode+'-'+case['id']+'-scripted-Core',[tools['vive'],'check',checked])
                tape=study/'inputs.json';tape.write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']])])+'\n');inputs[str(tape)]=h.guarded_identity(tape)
                observed=json.loads(run(mode+'-'+case['id']+'-Reference',[args.lake,'env','lean','--run',REFERENCE,checked,tape]))
                require(len(observed)==1 and (observed[0]['id'],observed[0]['ok'],observed[0]['words'],observed[0]['elements_held'])==(row['id'],row['ok'],row['words'],0),'scripted public outcome differs: '+case['id'])
                report['reference'].append(dict(mode=mode,id=case['id'],observed=observed[0]))
                if 'actions' in case:
                    expected=probe_rows[case['id']];tape=study/'model-state-inputs.json'
                    tape.write_text(json.dumps([dict(id=case['id'],procedure='model_prefix_probe',inputs=[dict(kind='word',value=v) for v in expected['inputs']])])+'\n');inputs[str(tape)]=h.guarded_identity(tape)
                    state=json.loads(run(mode+'-'+case['id']+'-model-state',[args.lake,'env','lean','--run',REFERENCE,checked,tape]))
                    require(len(state)==1 and (state[0]['ok'],state[0]['words'],state[0]['elements_held'])==(True,expected['words'],0),'scripted private suffix state differs')
                    report['model_state'].append(dict(mode=mode,id=case['id'],observed=state[0],scope='Same four reused contexts; symbolic private model only, not Source/native projection.'))
            for opt in ('0','2'):
                binary=work/('native-O'+opt);compile_(mode+'-cc-O'+opt,c,binary,opt)
                for i,(case,row) in enumerate(zip(cases,wires)):
                    observed=json.loads(run(mode+'-O'+opt+'-'+case['id'],[binary,i,*row['inputs']]))
                    require(observed==expected_native(case,row),'native full observation differs: '+case['id'])
                    report['native'].append(dict(mode=mode,opt='O'+opt,id=case['id'],observed=observed,binary=h.identity(binary)));save()
        original=source.read_text()
        refusals={
            'abandon-Dirty':replace_dirty_body(original,'return Discarded();'),
            'copy-Dirty':original.replace('checked := Tiny(guard);','copy := dirty; checked := Tiny(guard);'),
            'close-wrong-nominal':original.replace('match discard_dirty(dirty)','match close_clean(dirty)',1),
            'retry-consumed-close':original.replace('Ok(_) => { return Done(); }','Ok(_) => { again := close_clean(empty); return Done(); }',1),
            'retry-consumed-close-error':original.replace('Err(c) => { return Close(c); }','Err(c) => { again := close_clean(empty); return Close(c); }',1)}
        for label,text in refusals.items():
            path=out/(label+'.vive');path.write_text(text);inputs[str(path)]=h.guarded_identity(path)
            observed=run(label,[ROOT/'surface/vive','check',path,'--core-library',provider,'--core-query','compiled','--lake',args.lake],reject=True)
            report['refusals'].append(dict(id=label,observed=observed))
        mutant=out/'discard-but-Done.vive';mutant.write_text(replace_dirty_body(original,'match discard_dirty(dirty) { Ok(_) => { return Done(); } Err(c) => { return DiscardFailure(c); } }'));inputs[str(mutant)]=h.guarded_identity(mutant)
        program=out/'mutant.vive';c=out/'mutant.c';emit('mutant-source',mutant,provider,program,'shared');run('mutant-Core',[tools['vive'],'check',program]);export('mutant-export',program,c)
        binary=out/'mutant-source';compile_('mutant-source-cc',c,binary,'2')
        observed=json.loads(run('mutant-source-native',[binary,0,*wires[0]['inputs']]))
        require(observed['words']==wires[0]['words'] and observed!=expected_native(cases[0],wires[0]),'same-score source data fault escaped observer')
        report['mutants'].append(dict(id='discard-but-report-Done',Core_admitted=True,same_public_words=True,observed=observed))
        binary=out/'mutant-data';compile_('mutant-data-cc',generated['shared'][1],binary,'2',['-DREFUSAL_MUTATE=1'])
        observed=json.loads(run('mutant-data-native',[binary,1,*wires[1]['inputs']]))
        require(observed['words']==wires[1]['words'] and observed!=expected_native(cases[1],wires[1]),'same-score foreign queue fault escaped observer')
        report['mutants'].append(dict(id='corrupt-retained-queue',trusted_foreign_fault=True,same_public_words=True,observed=observed))
        if args.prefix:
            binary=out/'mutant-prefix';compile_('mutant-prefix-cc',generated['shared'][1],binary,'2',['-DPREFIX_REPLAY=1'])
            observed=json.loads(run('mutant-prefix-native',[binary,12,*wires[12]['inputs']]))
            require(observed['words']==wires[12]['words'] and observed!=expected_native(cases[12],wires[12]),'same-score duplicated-prefix fault escaped observer')
            require(observed['actor']['sink']==[wires[12]['inputs'][0],*wires[12]['inputs'][:2]],'prefix fault did not actually duplicate the first byte')
            report['mutants'].append(dict(id='replay-original-after-prefix',trusted_foreign_fault=True,same_public_words=True,observed=observed))
        if args.prefix:
            work=out/'mutant-model';work.mkdir();provider_path=work/'provider.vive'
            original_model=progress.source(cases[12]['actions'])+'\n'+probe
            broken=original_model.replace('  drop head\n  move tail head\n  set tail 0','  drop tail\n  set tail 0',1)
            require(broken!=original_model,'model fault selector disappeared')
            provider_path.write_text(broken);inputs[str(provider_path)]=h.guarded_identity(provider_path)
            program=work/'program.vive';emit('mutant-model-source',source,provider_path,program,'shared');run('mutant-model-Core',[tools['vive'],'check',program])
            tape=work/'inputs.json';tape.write_text(json.dumps([dict(id='score',procedure='surface_export',inputs=[dict(kind='word',value=v) for v in wires[12]['inputs']]),dict(id='state',procedure='model_prefix_probe',inputs=[dict(kind='word',value=v) for v in probe_rows[cases[12]['id']]['inputs']])])+'\n');inputs[str(tape)]=h.guarded_identity(tape)
            observed=json.loads(run('mutant-model-Reference',[args.lake,'env','lean','--run',REFERENCE,program,tape]))
            require(len(observed)==2 and observed[0]['words']==wires[12]['words'] and observed[1]['words']!=probe_rows[cases[12]['id']]['words'],'same-score wrong scripted suffix escaped state probe')
            report['model_faults'].append(dict(id='keep-old-head-in-scripted-suffix',Core_admitted=True,same_public_words=True,observed=observed,scope='Symbolic model-private state only; not native data.'))
        require((len(report['reference']),len(report['native']),len(report['refusals']),len(report['mutants']))==(2*len(cases),4*len(cases),5,3 if args.prefix else 2),'incomplete writer matrix')
        require((len(report['model_state']),len(report['model_faults']))==((8,1) if args.prefix else (0,0)),'incomplete model-state observations')
        guard();report.update(inputs_after={p:h.identity(Path(p)) for p in inputs},tools_after={n:h.identity(p) for n,p in tools.items()},lean_artifacts_after={n:h.identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][p]['sha256']==v['sha256'] for p,v in inputs.items()),'input bytes changed')
        report.update(status='passed',counts=dict(manual_histories=len(cases),reference=len(report['reference']),model_state=len(report['model_state']),model_faults=len(report['model_faults']),native=len(report['native']),Source_refusals=len(report['refusals']),same_score_semantic_faults=len(report['mutants'])),command_exits={str(code):sum(c['exit']==code for c in report['commands']) for code in {c['exit'] for c in report['commands']}});exit_code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        for path in owned:
            if path.is_file() and path.read_bytes()[:4]==b'\x7fELF':
                report['retired'].append(dict(path=str(path),**h.identity(path)));path.unlink()
        save();(out/'actual.exit').write_text(str(exit_code)+'\n')
    print('Buffered writer: '+report['status']);return exit_code


if __name__=='__main__':raise SystemExit(main())
