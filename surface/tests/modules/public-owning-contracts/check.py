"""Public Source-only owning contracts: reused histories and one discard policy."""
import argparse
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'

# Frozen before execution, independently of emitted code. The retained scenario1
# supplies DirtyLeft7 after writing byte17; this client discards byte33 instead
# of retrying it. Same stimulus/adapter, deliberately different client policy.
ALTERNATE = dict(id='known-suffix-discard-seven', inputs=[17,33,0,0],
    expected=dict(events=['open:W17','queue:W17:17,33','write-prefix:W17:17',
        'pending:W17:7','discard:W17:33:ok'],
        custody_path=['Clean','Dirty','Dirty','Dirty','Dead'], sink=[17],
        actual_write_requests=[[17]], actual_write_results=[1],
        released_tracking_bytes=[], known_pending_after_selection=[33],
        counts=dict(flush_outcome_calls=1,retry_calls=0,resolve_calls=0,
            release_calls=0,dirty_discard_calls=1,unknown_release_calls=0,
            clean_close_calls=0,write_attempts=1,writes=1,close_attempts=1,closes=1)))
ALTERNATE_WIRE = dict(ok=True,words=[2650112],inputs=[17,33,0,0])


def alternate_client(sources):
    text=sources.client_source()
    start=text.index('            DirtyLeft(pending,first) => {')
    stop=text.index('            NoReceipt(uncertain,first) => {',start)
    return text[:start]+'''            DirtyLeft(pending,first) => {
              match w.discard_dirty(pending) {
                Ok(_) => { return score(10,first,0,0); }
                Err(c) => { return score(11,first,c,0); }
              }
            }
'''+text[stop:]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], cleanup_reference=[],
                  native=[], cleanup_native=[], faults=[], holdout=[],
                  alternate_reference=[],alternate_native=[],retired=[])
    owned, exit_code = [], 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        guarded=['core','surface/compiler','surface/tools','surface/vive',
                 str(HERE.relative_to(ROOT)),str(PRIOR.relative_to(ROOT)),
                 'surface/tests/host-ordering/HostReference.lean',
                 'surface/authoring/consuming-variants/fused-source.vive']
        require(not git('status','--porcelain','--untracked-files=no','--',*guarded), 'guarded source is dirty')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        cc=shutil.which(args.cc)
        require(cc,'C compiler required')
        tools = {n: ROOT/'core/.lake/build/bin'/n for n in ('vive','nativeC','declarations','surfaceCompiler')}
        stats = {n:(p.stat().st_size,p.stat().st_mtime_ns) for n,p in tools.items()}
        env = dict(os.environ, PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))

        def run(label, argv, expected=0):
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded),'guarded source changed')
            require(all((p.stat().st_size,p.stat().st_mtime_ns) == stats[n] for n,p in tools.items()), 'tool changed')
            r = subprocess.run(list(map(str,argv)),cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
            report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit=r.returncode,stdout=r.stdout,stderr=r.stderr))
            save()
            require(r.returncode == expected,label+': unexpected exit '+str(r.returncode))
            return r.stdout

        sources = load('module_sources',HERE/'sources.py')
        prior = load('writer_receiver',PRIOR/'check.py')
        model = load('writer_model',PRIOR/'model.py')
        cases = json.loads((PRIOR/'CASES.json').read_text())['rows']
        wires = json.loads((PRIOR/'WIRE.json').read_text())['rows']
        controls = json.loads((PRIOR/'CLEANUP-CONTROLS.json').read_text())['rows']
        require(len(cases)==6 and len(controls)==3,'cohort changed')
        for name,pin in (('CASES.json','ad72cdb1a'),('WIRE.json','ad72cdb1a'),
                         ('CLEANUP-CONTROLS.json','58f0c8d1d')):
            path=PRIOR/name
            require(path.read_bytes()==subprocess.check_output(['git','show',
                pin+':'+str(path.relative_to(ROOT))],cwd=ROOT),'frozen cohort changed: '+name)
        source = sources.materialize(out)
        report.update(revision=revision,scope='Informed reuse: original six histories plus three separate cleanup controls; one later CloseErr7 score holdout. One independently specified discard-policy history uses retained DirtyLeft7 stimulus/actor. Not eleven fresh independent stimuli, native refinement, OS uncertainty, provider mutation or complete cost evidence.', build='Prebuilt tools; tool size/mtime, tracked-source cleanliness and HEAD stability, not a full import-closure/clean-room qualification.',alternate_expected=ALTERNATE,alternate_wire=ALTERNATE_WIRE,cc=cc)
        before = json.loads(run('provider-before',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))

        def emit(label, provider, target, mode, entry_source=None):
            run(label,[ROOT/'surface/vive','emit-core-export',entry_source or source,'--entry','run','--calls',mode,
                '--core-library',provider,'--core-query','compiled','--lake',args.lake,'--output',target])
            run(label+'-Core',[tools['vive'],'check',target])

        api = json.loads(run('client-api',[ROOT/'surface/vive','api',source,'--entry','run',
            '--core-library',PRIOR/'provider.vive','--core-query','compiled','--lake',args.lake]))
        require(api['functions']['run']==dict(parameters=[['a','writer_contract.Byte'],['b','writer_contract.Byte'],['should_resolve','Bool'],['guard','client.Guard']],result='client.Score'),'closed API differs')
        require(not any(k in api for k in ('resources','sums','records')),'private carriers escaped API')
        report['api']=api
        for mode in ('inline','shared'):
            work=out/mode;work.mkdir();target=work/'native.vive';c=work/'native.c'
            emit(mode+'-native',PRIOR/'provider.vive',target,mode)
            c.write_text(run(mode+'-nativeC',[tools['nativeC'],'export',target,'surface_export','vive_writer_run','--trust-foreign-module',PRIOR/'provider.vive']))
            run(mode+'-missing-grant',[tools['nativeC'],'export',target,'surface_export','vive_writer_run'],expected=1)
            require('requires host trust for declaring module' in report['commands'][-1]['stderr'],'unrelated trust refusal')
            for i,row in enumerate(cases+controls):
                study=work/row['id'];study.mkdir();provider=study/'provider.vive'
                actions=row['actions'] if i<6 else cases[2 if i==8 else 0]['actions']
                provider.write_text(model.source(actions,core_refusal=i==7,invalid_payload=i==8))
                core=study/'program.vive';emit(mode+'-'+row['id'],provider,core,mode)
                wire=wires[i] if i<6 else dict(ok=False,words=[],inputs=row['inputs'])
                tape=study/'input.json';tape.write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=int(v)) for v in wire['inputs']])])+'\n')
                obs=json.loads(run(mode+'-'+row['id']+'-Reference',[args.lake,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',core,tape]))
                require(len(obs)==1 and (obs[0]['ok'],obs[0]['words'],obs[0]['elements_held'])==(wire['ok'],wire['words'],0),'Reference differs: '+row['id'])
                report['reference' if i<6 else 'cleanup_reference'].append(dict(mode=mode,id=row['id'],observed=obs[0]))
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(mode+'-cc'+opt,[cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',c,PRIOR/'writer_actor.c',PRIOR/'host.c','-o',binary])
                for i,row in enumerate(cases+controls):
                    obs=json.loads(run(mode+'-O'+opt+'-'+row['id'],[binary,i,*map(int,row['inputs'])]))
                    if i<6:prior.compare_native(obs,row,wires[i])
                    else:
                        a=obs['actor'];require((obs['ok'],obs['words'],obs['raw_words'])==(False,[],[987654321]),'cleanup publication differs')
                        require((a['sink'],a['final_live'],a['phase'],a['terminal_count'],a['counts']['close_attempts'],a['counts']['closes'])==([],False,'Dead',1,1,1),'cleanup state differs')
                        for key in ('flush_outcome_calls','dirty_discard_calls','unknown_release_calls'):require(a['counts'][key]==row['expected'][key],'cleanup '+key)
                    report['native' if i<6 else 'cleanup_native'].append(dict(mode=mode,opt=opt,id=row['id'],observed=obs))
            binary=work/'native-replay';owned.append(binary)
            run(mode+'-cc-replay',[cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-DRELEASE_REPLAY','-O2','-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',c,PRIOR/'writer_actor.c',PRIOR/'host.c','-o',binary])
            for i in (2,3,4):
                obs=json.loads(run(mode+'-replay-'+cases[i]['id'],[binary,i,*map(int,cases[i]['inputs'])]))
                require((obs['ok'],obs['words'])==(wires[i]['ok'],wires[i]['words']),'fault changed public result')
                try:prior.compare_native(obs,cases[i],wires[i])
                except ValueError as detected:report['faults'].append(dict(mode=mode,id=cases[i]['id'],detected=str(detected),observed=obs))
                else:raise ValueError('same-score replay fault escaped observer')
            alternate=work/'alternate';alternate.mkdir()
            alternate_source=sources.materialize(alternate,client=alternate_client(sources))
            scripted=alternate/'scripted-provider.vive'
            scripted.write_text(model.source(cases[1]['actions']))
            alt_core=alternate/'scripted.vive'
            emit(mode+'-alternate-scripted',scripted,alt_core,mode,alternate_source)
            tape=alternate/'input.json'
            tape.write_text(json.dumps([dict(id=ALTERNATE['id'],procedure='surface_export',
                inputs=[dict(kind='word',value=v) for v in ALTERNATE['inputs']])])+'\n')
            observed=json.loads(run(mode+'-alternate-Reference',[args.lake,'env','lean','--run',
                ROOT/'surface/tests/host-ordering/HostReference.lean',alt_core,tape]))
            require(len(observed)==1 and
                (observed[0]['ok'],observed[0]['words'],observed[0]['elements_held'])==
                (True,[2650112],0),'alternate Reference differs')
            report['alternate_reference'].append(dict(mode=mode,id=ALTERNATE['id'],observed=observed[0]))
            alt_native=alternate/'native.vive';alt_c=alternate/'native.c'
            emit(mode+'-alternate-native',PRIOR/'provider.vive',alt_native,mode,alternate_source)
            alt_c.write_text(run(mode+'-alternate-nativeC',[tools['nativeC'],'export',alt_native,
                'surface_export','vive_writer_run','--trust-foreign-module',PRIOR/'provider.vive']))
            for opt in ('0','2'):
                binary=alternate/('native-O'+opt);owned.append(binary)
                run(mode+'-alternate-cc'+opt,[cc,'-std=c11','-D_POSIX_C_SOURCE=200809L',
                    '-O'+opt,'-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',
                    alt_c,PRIOR/'writer_actor.c',PRIOR/'host.c','-o',binary])
                observed=json.loads(run(mode+'-alternate-native'+opt,[binary,1,*ALTERNATE['inputs']]))
                prior.compare_native(observed,ALTERNATE,ALTERNATE_WIRE)
                require(observed['actor']['discarded']==[33],'alternate discarded suffix differs')
                report['alternate_native'].append(dict(mode=mode,opt=opt,id=ALTERNATE['id'],observed=observed))
            actions=deepcopy(cases[0]['actions']);actions['close']={'err':7}
            provider=work/'holdout-provider.vive';provider.write_text(model.source(actions));core=work/'holdout.vive';emit(mode+'-holdout',provider,core,mode)
            tape=work/'holdout-input.json';tape.write_text(json.dumps([dict(id='close-err7',procedure='surface_export',inputs=[dict(kind='word',value=v) for v in (17,33,0,0)])])+'\n')
            obs=json.loads(run(mode+'-holdout-Reference',[args.lake,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',core,tape]))
            require((obs[0]['ok'],obs[0]['words'])==(True,[2125824]),'CloseErr7 holdout differs')
            report['holdout'].append(dict(mode=mode,kind='Reference-score-only',observed=obs))
            holdout_c=work/'holdout.c';holdout_c.write_text(run(mode+'-holdout-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_writer_run']))
            observer=work/'holdout-main.c';observer.write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <inttypes.h>\n#include <stdio.h>\nextern bool vive_writer_run(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);\nint main(void){uint64_t v=987654321;bool ok=vive_writer_run(17,33,0,0,&v);printf("%u %" PRIu64 "\\n",(unsigned)ok,v);return 0;}\n')
            for opt in ('0','2'):
                binary=work/('holdout-O'+opt);owned.append(binary)
                run(mode+'-holdout-cc'+opt,[cc,'-std=c11','-O'+opt,'-I',ROOT/'core/runtime',holdout_c,observer,'-o',binary])
                observed=run(mode+'-holdout-native'+opt,[binary]).strip()
                require(observed=='1 2125824','CloseErr7 native score differs')
                report['holdout'].append(dict(mode=mode,kind='native-scripted-score-only',opt=opt,observed=observed))
        require(before==json.loads(run('provider-after',[tools['declarations'],'--snapshot',PRIOR/'provider.vive'])),'provider changed')
        groups=('reference','cleanup_reference','native','cleanup_native','faults','holdout',
                'alternate_reference','alternate_native')
        require(tuple(len(report[k]) for k in groups)==(12,6,24,12,6,6,2,4),'incomplete matrix')
        report.update(status='passed',counts={k:len(report[k]) for k in groups},
            command_exits={str(code):sum(c['exit']==code for c in report['commands'])
                           for code in {c['exit'] for c in report['commands']}});exit_code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        for binary in owned:
            if binary.is_file():
                st=binary.stat();report['retired'].append(dict(path=str(binary),bytes=st.st_size,allocated=st.st_blocks*512));binary.unlink()
        save();(out/'actual.exit').write_text(str(exit_code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return exit_code


if __name__=='__main__':raise SystemExit(main())
