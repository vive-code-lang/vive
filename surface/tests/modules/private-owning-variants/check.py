"""Replay retained writer histories through a private owning module boundary."""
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
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], cleanup_reference=[],
                  native=[], cleanup_native=[], faults=[], holdout=[], retired=[])
    owned, exit_code = [], 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(not git('status','--porcelain','--untracked-files=no','--','core',str(HERE.relative_to(ROOT))), 'guarded source is dirty')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        tools = {n: ROOT/'core/.lake/build/bin'/n for n in ('vive','nativeC','declarations','surfaceCompiler')}
        stats = {n:(p.stat().st_size,p.stat().st_mtime_ns) for n,p in tools.items()}
        env = dict(os.environ, PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))

        def run(label, argv, expected=0):
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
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
        source = sources.materialize(out)
        report.update(revision=revision,scope='Informed reuse: original six histories plus three separate cleanup controls; one later CloseErr7 score holdout. Not ten new independent histories, native refinement, OS uncertainty, provider mutation or complete cost evidence.', build='Prebuilt tools; tool size/mtime and HEAD stability, not a full import-closure/clean-room qualification.')
        before = json.loads(run('provider-before',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))

        def emit(label, provider, target, mode):
            run(label,[ROOT/'surface/vive','emit-core-export',source,'--entry','run','--calls',mode,
                '--core-library',provider,'--core-query','compiled','--lake',args.lake,'--output',target])
            run(label+'-Core',[tools['vive'],'check',target])

        api = json.loads(run('client-api',[ROOT/'surface/vive','api',source,'--entry','run',
            '--core-library',PRIOR/'provider.vive','--core-query','compiled','--lake',args.lake]))
        require(api['functions']['run']==dict(parameters=[['a','worker.Byte'],['b','worker.Byte'],['should_resolve','Bool'],['guard','worker.Guard']],result='worker.Score'),'closed API differs')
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
                run(mode+'-cc'+opt,[shutil.which('cc'),'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',c,PRIOR/'writer_actor.c',PRIOR/'host.c','-o',binary])
                for i,row in enumerate(cases+controls):
                    obs=json.loads(run(mode+'-O'+opt+'-'+row['id'],[binary,i,*map(int,row['inputs'])]))
                    if i<6:prior.compare_native(obs,row,wires[i])
                    else:
                        a=obs['actor'];require((obs['ok'],obs['words'],obs['raw_words'])==(False,[],[987654321]),'cleanup publication differs')
                        require((a['sink'],a['final_live'],a['phase'],a['terminal_count'],a['counts']['close_attempts'],a['counts']['closes'])==([],False,'Dead',1,1,1),'cleanup state differs')
                        for key in ('flush_outcome_calls','dirty_discard_calls','unknown_release_calls'):require(a['counts'][key]==row['expected'][key],'cleanup '+key)
                    report['native' if i<6 else 'cleanup_native'].append(dict(mode=mode,opt=opt,id=row['id'],observed=obs))
            binary=work/'native-replay';owned.append(binary)
            run(mode+'-cc-replay',[shutil.which('cc'),'-std=c11','-D_POSIX_C_SOURCE=200809L','-DRELEASE_REPLAY','-O2','-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',c,PRIOR/'writer_actor.c',PRIOR/'host.c','-o',binary])
            for i in (2,3,4):
                obs=json.loads(run(mode+'-replay-'+cases[i]['id'],[binary,i,*map(int,cases[i]['inputs'])]))
                require((obs['ok'],obs['words'])==(wires[i]['ok'],wires[i]['words']),'fault changed public result')
                try:prior.compare_native(obs,cases[i],wires[i])
                except ValueError as detected:report['faults'].append(dict(mode=mode,id=cases[i]['id'],detected=str(detected),observed=obs))
                else:raise ValueError('same-score replay fault escaped observer')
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
                run(mode+'-holdout-cc'+opt,[shutil.which('cc'),'-std=c11','-O'+opt,'-I',ROOT/'core/runtime',holdout_c,observer,'-o',binary])
                observed=run(mode+'-holdout-native'+opt,[binary]).strip()
                require(observed=='1 2125824','CloseErr7 native score differs')
                report['holdout'].append(dict(mode=mode,kind='native-scripted-score-only',opt=opt,observed=observed))
        require(before==json.loads(run('provider-after',[tools['declarations'],'--snapshot',PRIOR/'provider.vive'])),'provider changed')
        require(tuple(len(report[k]) for k in ('reference','cleanup_reference','native','cleanup_native','faults','holdout'))==(12,6,24,12,6,6),'incomplete matrix')
        report.update(status='passed',counts={k:len(report[k]) for k in ('reference','cleanup_reference','native','cleanup_native','faults','holdout')});exit_code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        for binary in owned:
            if binary.is_file():
                st=binary.stat();report['retired'].append(dict(path=str(binary),bytes=st.st_size,allocated=st.st_blocks*512));binary.unlink()
        save();(out/'actual.exit').write_text(str(exit_code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return exit_code


if __name__=='__main__':raise SystemExit(main())
