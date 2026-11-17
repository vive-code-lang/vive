"""Replay frozen incoming owning-sum policies; no helper-entry marker claim."""
import argparse
import hashlib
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
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(left, right):
    return json.dumps(left, sort_keys=True, allow_nan=False) == json.dumps(right, sort_keys=True, allow_nan=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('output', 'lake', 'cc'):
        parser.add_argument('--'+name, type=Path, required=True)
    for name in ('revision', 'tools-source'):
        parser.add_argument('--'+name, required=True)
    for name in ('candidate', 'control'):
        parser.add_argument('--'+name, type=Path, default=HERE/(name+'.vive'))
    args = parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')), 'fresh absolute /tmp output required')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], reference=[], native=[], retired=[], apis={})
    owned, code = [], 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        require(sys.platform.startswith('linux'), 'Linux actor required')
        require(all(re.fullmatch('[0-9a-f]{40}', x) for x in (args.revision,args.tools_source)), 'full revision/tool-source pins required')
        revision = git('rev-parse', 'HEAD')
        require(revision == args.revision and git('rev-parse',args.tools_source) == args.tools_source, 'revision differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)), 'absolute Lake/system CC required')
        tools = {n:ROOT/'core/.lake/build/bin'/n for n in ('vive','nativeC','declarations','surfaceCompiler','packageCore')}
        tools.update(lake=args.lake, lean=args.lake.parent/'lean', cc=args.cc)
        require(all(getattr(args,n).is_absolute() for n in ('candidate','control')), 'absolute tracked fixture paths required')
        fixtures = {n:getattr(args,n).resolve() for n in ('candidate','control')}
        sources_path = ROOT/'surface/tests/modules/public-owning-contracts/sources.py'
        reference = ROOT/'surface/tests/host-ordering/HostReference.lean'
        selected = [Path(__file__).resolve(),HERE/'EXPECTATIONS.json',HERE/'CONTRACT.md',HERE/'SHA256.json',
                    sources_path,ROOT/'surface/authoring/consuming-variants/fused-source.vive',reference,
                    ROOT/'surface/vive',ROOT/'core/lean-toolchain',PRIOR/'model.py',PRIOR/'provider.vive',
                    PRIOR/'writer_actor.c',PRIOR/'writer_actor.h',PRIOR/'host.c',*fixtures.values(),
                    *sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs = {}
        for path in selected:
            relative = path.relative_to(ROOT).as_posix()
            frozen = subprocess.check_output(['git','show',revision+':'+relative],cwd=ROOT)
            require(path.read_bytes() == frozen, 'input differs from pinned Git: '+relative)
            blobs[relative] = git('rev-parse',revision+':'+relative)
        guarded = ['core','surface/compiler','surface/tools','surface/vive',*blobs]
        stats = {str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*tools.values(),*selected]}
        identities = {str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in [*tools.values(),*selected]}
        env = dict(os.environ, PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))

        def register(path):
            s = path.stat()
            stats[str(path)] = (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)

        def guard():
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded), 'guarded source changed')
            for path,identity in stats.items():
                s = Path(path).stat()
                require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns) == identity, 'tool/input changed: '+path)

        def run(label, argv, expected=0):
            guard()
            command = list(map(str,argv));started = time.monotonic()
            try:
                r = subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row = dict(label=label,argv=command,expected=expected,exit=r.returncode,stdout=r.stdout,stderr=r.stderr)
            except subprocess.TimeoutExpired as error:
                def text(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                row = dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=text(error.stdout),stderr=text(error.stderr))
                report['child_timeout'] = True
                report['commands'].append(row);save();raise
            row['seconds'] = time.monotonic()-started
            report['commands'].append(row);save()
            require(r.returncode == expected,label+': unexpected exit '+str(r.returncode))
            guard()
            return r.stdout

        packet = json.loads((HERE/'EXPECTATIONS.json').read_text());rows = packet['rows']
        require(len(rows)==13 and len({r['id'] for r in rows})==13, 'frozen context count differs')
        require(sha(HERE/'EXPECTATIONS.json') == json.loads((HERE/'SHA256.json').read_text())['EXPECTATIONS.json'], 'literal expectations changed')
        sources = load('incoming_sum_contracts',sources_path)
        model = load('incoming_sum_model',PRIOR/'model.py')
        clients, scripted = {}, []
        for treatment,fixture in fixtures.items():
            work = out/treatment;work.mkdir()
            clients[treatment] = sources.materialize(work,client=fixture.read_text())
            require(clients[treatment].read_bytes()==fixture.read_bytes(), 'fixture bytes changed during materialization')
            for mode in ('inline','shared'):
                for row in rows:
                    study = work/mode/row['id'];study.mkdir(parents=True)
                    provider = study/'provider.vive';provider.write_text(model.source(row['actions'],**row['model_flags']))
                    tape = study/'input.json';tape.write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']])])+'\n')
                    scripted.append((treatment,mode,row,provider,tape,study/'program.vive'))
        for p in out.rglob('*'):
            if p.is_file():register(p)
        plan = dict(revision=revision,tools_source_declared=args.tools_source,input_blobs=blobs,inputs=identities,
                    fixtures={n:str(p) for n,p in fixtures.items()},cohorts=packet['cohorts'],rows=rows,
                    expected_counts=dict(reference=52,native=104,commands=288),scope='Thirteen reused/additive contexts; treatment/call/optimization repetitions, not new histories.',
                    limits=['Code64 validates provider result before candidate helper entry; not helper-owned payload-defense evidence.',
                            'No entry marker, close/discard Err7 native stimulus, package/edit/cache gate, native theorem or performance claim.',
                            'Selected source/tool identities and declared build source are recorded, not clean-room/full SDK closure qualification.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=revision,tools_source_declared=args.tools_source,input_blobs=blobs,inputs=identities,scope=plan['scope'],limits=plan['limits'])
        options = ['--entry','run','--core-query','compiled','--lake',args.lake]
        before = json.loads(run('provider-before',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))
        for treatment,client in clients.items():
            api = json.loads(run(treatment+'-api',[ROOT/'surface/vive','api',client,*options,'--core-library',PRIOR/'provider.vive']))
            report['apis'][treatment] = api;save()
        require(exact(report['apis']['candidate'],report['apis']['control']), 'scalar public APIs differ')
        def emit(label,client,provider,target,mode):
            run(label,[ROOT/'surface/vive','emit-core-export',client,*options,'--calls',mode,'--core-library',provider,'--output',target])
            register(target);run(label+'-Core',[tools['vive'],'check',target])
        for treatment,mode,row,provider,tape,core in scripted:
            label = treatment+'-'+mode+'-'+row['id']
            emit(label,clients[treatment],provider,core,mode)
            obs = json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reference,core,tape]))
            report['reference'].append(dict(treatment=treatment,mode=mode,id=row['id'],observed=obs));save()
            require(len(obs)==1 and obs[0]['id']==row['id'] and exact({k:obs[0][k] for k in ('ok','words','elements_held')},row['expected_reference']),label+': Reference differs')
        for treatment,client in clients.items():
            for mode in ('inline','shared'):
                work = out/treatment/mode;core=work/'native.vive';c=work/'native.c';label=treatment+'-'+mode
                emit(label+'-native',client,PRIOR/'provider.vive',core,mode)
                c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_writer_run','--trust-foreign-module',PRIOR/'provider.vive']))
                require(re.search(r'bool\s+vive_writer_run\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',c.read_text()), 'actual scalar C prototype differs')
                register(c)
                run(label+'-missing-grant',[tools['nativeC'],'export',core,'surface_export','vive_writer_run'],expected=1)
                require('requires host trust for declaring module' in report['commands'][-1]['stderr'],'unrelated grant refusal')
                for opt in ('0','2'):
                    binary=work/('native-O'+opt);owned.append(binary)
                    run(label+'-cc-O'+opt,[args.cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',c,PRIOR/'writer_actor.c',PRIOR/'host.c','-o',binary]);register(binary)
                    for row in rows:
                        obs=json.loads(run(label+'-O'+opt+'-'+row['id'],[binary,row['actor_scenario'],*row['inputs']]))
                        report['native'].append(dict(treatment=treatment,mode=mode,opt=opt,id=row['id'],observed=obs));save()
                        require(exact(obs,row['expected_native']),row['id']+': full NativeJSON differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))),'provider changed')
        require((len(report['reference']),len(report['native']))==(52,104),'incomplete matrix')
        require(len(report['commands'])==288, 'incomplete command matrix')
        guard();report.update(status='passed',counts=dict(reference=52,native=104,contexts=13,commands=288),command_exits={str(x):sum(c['exit']==x for c in report['commands']) for x in (0,1)});code=0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):
            report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for p in owned:
                if p.is_file():
                    s=p.stat();report['retired'].append(dict(path=str(p),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(p)));p.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
