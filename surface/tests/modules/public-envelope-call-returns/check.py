"""Representative public/imported returned Source calls; reused full actors."""
import argparse
from copy import deepcopy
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
PACKET = '0caf9e9928423492acdac92b647052967c177adb'
HOST = ROOT/'surface/tests/modules/public-envelope-returns/host.c'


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
        sources_path = HERE/'sources.py'
        packet = json.loads((HERE/'CASES.json').read_text())
        effects_path = ROOT/packet['existing_effects']['path']
        reference = ROOT/'surface/tests/host-ordering/HostReference.lean'
        origins=json.loads((HERE/'ORIGINS.json').read_text())
        selected = [Path(__file__).resolve(),HERE/'CASES.json',HERE/'CONTRACT.md',HERE/'ORIGINS.json',*[ROOT/p for p in origins['unchanged']],
                    sources_path,ROOT/'surface/tests/modules/public-owning-contracts/sources.py',effects_path,
                    ROOT/'surface/authoring/consuming-variants/fused-source.vive',reference,
                    ROOT/'surface/vive',ROOT/'core/lean-toolchain',PRIOR/'model.py',PRIOR/'provider.vive',
                    PRIOR/'writer_actor.c',PRIOR/'writer_actor.h',HOST,
                    *sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs = {}
        for path in selected:
            relative = path.relative_to(ROOT).as_posix()
            frozen = subprocess.check_output(['git','show',revision+':'+relative],cwd=ROOT)
            require(path.read_bytes() == frozen, 'input differs from pinned Git: '+relative)
            blobs[relative] = git('rev-parse',revision+':'+relative)
        packet_revision=git('rev-parse',PACKET)
        for name in ['sources.py','CASES.json','ORIGINS.json']:
            require((HERE/name).read_bytes()==subprocess.check_output(['git','show',packet_revision+':'+str((HERE/name).relative_to(ROOT))],cwd=ROOT),'frozen packet changed: '+name)
        for path,identity in origins['unchanged'].items():
            require(sha(ROOT/path)==identity['sha256'] and blobs[path]==identity['git_blob'],'unchanged original input differs: '+path)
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
                row = dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=text(error.stdout),stderr=text(error.stderr),seconds=time.monotonic()-started)
                report['child_timeout'] = True
                report['commands'].append(row);save();raise
            row['seconds'] = time.monotonic()-started
            report['commands'].append(row);save()
            require(r.returncode == expected,label+': unexpected exit '+str(r.returncode))
            guard()
            return r.stdout

        require(sha(effects_path)==packet['existing_effects']['sha256'] and blobs[effects_path.relative_to(ROOT).as_posix()]==packet['existing_effects']['git_blob'], 'referenced effects changed')
        effects = {r['id']:r for r in json.loads(effects_path.read_text())['rows']}
        require(len(packet['rows'])==len({r['id'] for r in packet['rows']})==6 and
                {r['effects_id'] for r in packet['rows']} <= set(effects), 'six frozen contexts required')
        rows_by_client = {}
        for client in ('a','b'):
            rows_by_client[client] = []
            for publication in packet['rows']:
                original = effects[publication['effects_id']];value = publication['clients'][client]
                require(publication['actor_scenario']==original['actor_scenario'],'effect-linked scenario differs')
                require(len(publication['inputs'])==4, 'four literal inputs required')
                row = {k:deepcopy(original[k]) for k in ('actor_scenario','actions','model_flags')}
                row['inputs'] = deepcopy(publication['inputs'])
                row.update(id=publication['id'],effects_id=publication['effects_id'],failure_location=publication['failure_location'])
                row['expected_reference'] = {k:deepcopy(value[k]) for k in ('ok','words','elements_held')}
                row['expected_native'] = {k:deepcopy(value[k]) for k in ('ok','words','raw_words')}
                row['expected_native']['actor'] = deepcopy(original['expected_native']['actor'])
                rows_by_client[client].append(row)
        sources = load('public_return_call_sources',sources_path)
        model = load('public_policy_model',PRIOR/'model.py')
        clients,policies,scripted = {},{},[]
        for treatment in ('control','candidate'):
            for client in ('a','b'):
                graph=treatment+'-'+client;work=out/graph
                clients[graph]=sources.materialize(work,repo=ROOT,treatment=treatment,client=client,
                                                   caller='public',target='imported')
                policies[graph]=work/'writer_forward.vive'
                for mode in ('inline','shared'):
                    for row in rows_by_client[client]:
                        study=work/mode/row['id'];study.mkdir(parents=True)
                        provider=study/'provider.vive';provider.write_text(model.source(row['actions'],**row['model_flags']))
                        tape=study/'input.json';tape.write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']])])+'\n')
                        scripted.append((graph,mode,row,provider,tape,study/'program.vive'))
        for p in out.rglob('*'):
            if p.is_file():register(p)
        plan = dict(revision=revision,tools_source_declared=args.tools_source,input_blobs=blobs,inputs=identities,
                    source_recipe=str(sources_path),packet_revision=packet_revision,rows=rows_by_client,publication_table=packet,
                    representative=dict(caller='public',target='imported',clients=['a','b'],treatments=['control','candidate'],calls=['inline','shared'],optimizations=['0','2']),
                    expected_counts=dict(reference=48,native=96,cells=8,executables=16,commands=310,exit0=294,exit1=8,exit2=8),
                    scope='Six retained contexts, representative public caller/imported callee only; Source visibility/chain variants stay component-only.',
                    limits=['Complete pinned actor objects and authored publications/inputs, not new independent writer histories.',
                            'Code64 remains opaque through returned Source calls; finish selected-field match refines late. A consuming cleanup Err7 does not replace a primary false trap.',
                            'No helper-entry or custody-timing proof from terminal counts; no new actor, provider, ABI, runtime, package/edit/cache, cost or native theorem claim.',
                            'Selected source/tool identities and declared build source are recorded, not clean-room/full SDK closure qualification.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=revision,tools_source_declared=args.tools_source,input_blobs=blobs,inputs=identities,packet_revision=packet_revision,scope=plan['scope'],limits=plan['limits'],native_observer=dict(path=str(HOST),sha256=sha(HOST),scope='Profile-local guarded output host; four-input ABI/complete actor JSON unchanged'))
        options = ['--core-query','compiled','--lake',args.lake]
        before = json.loads(run('provider-before',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))
        def check_api(actual,expected,policy):
            for key in ('module','profile','functions','domains'):
                require(exact(actual[key],expected[key]), 'exact selected API differs: '+key)
            semantic={k:v for k,v in actual.items() if k!='fingerprint'}
            require(actual['fingerprint']==hashlib.sha256(json.dumps(semantic,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest(), 'canonical API fingerprint differs')
            if 'resources' in expected:
                require(set(actual.get('resources',{}))==set(expected['resources']) and exact(actual.get('sums',{}),expected['sums']), 'policy owning closure differs')
                require(not any(k in actual for k in expected['forbidden_api_keys']), 'forbidden policy API key')
                require(all(json.dumps(t) not in json.dumps(semantic) for t in expected['forbidden_api_types']), 'body-only type leaked')
            else:
                require(not any(k in actual for k in expected['absent']) and not any(k in actual['functions'][next(iter(expected['functions']))] for k in expected['function_absent']), 'owning classification leaked into scalar API')
        for graph,client in clients.items():
            treatment,name=graph.split('-');policy=policies[graph];entry='forward'
            client_api=json.loads(run(graph+'-client-api',[ROOT/'surface/vive','api',client,'--entry','run',*options,'--core-library',PRIOR/'provider.vive']))
            policy_api=json.loads(run(graph+'-policy-api',[ROOT/'surface/vive','api',policy,'--entry',entry,*options,'--core-library',PRIOR/'provider.vive']))
            check_api(client_api,packet['client_api'][name],False);check_api(policy_api,packet['public_forward_api'],True)
            report['apis'][graph]=dict(client=client_api,policy=policy_api);save()
            inspected=json.loads(run(graph+'-client-context',[ROOT/'surface/vive','edit','inspect',client,'--entry','run','--context',*options,'--core-library',PRIOR/'provider.vive']))
            require(inspected['validation']=='surface-check-passed' and inspected['context_status']=='checked-signatures' and inspected['revision_scope']=='surface-source-graph-and-core-provider-closure', 'missing provider-bound checked policy context')
            forward=inspected['context']['functions']['writer_forward.forward']
            require(forward['parameters']==[['held','writer_contract.WriteState','take'],
                    ['before','writer_forward.Guard'],['inner','writer_policy.Guard']] and
                    forward['result']=='writer_contract.WriteState', 'forward context signature/origin differs')
            for owner,finalizer in packet['context_finalizers'].items():
                require(inspected['context']['resources'][owner]['trap_finalizer']==finalizer, 'finalizer origin changed')
            for mode in ('inline','shared'):
                rejected=out/graph/('forward-refused-'+mode+'.vive')
                run(graph+'-'+mode+'-forward-native-entry',[ROOT/'surface/vive','emit-core-export',policy,'--entry',packet['native_owning_entry']['entry'],'--calls',mode,*options,'--core-library',PRIOR/'provider.vive','--output',rejected],expected=2)
                require(json.loads(report['commands'][-1]['stderr'])['diagnostic']['code']=='S_ENTRY' and not rejected.exists(), 'policy native entry refusal differs')
        for client in ('a','b'):
            require(exact(report['apis']['control-'+client]['client'],report['apis']['candidate-'+client]['client']), 'treatment changed scalar client API')
        def emit(label,client,provider,target,mode):
            run(label,[ROOT/'surface/vive','emit-core-export',client,'--entry','run',*options,'--calls',mode,'--core-library',provider,'--output',target])
            register(target);run(label+'-Core',[tools['vive'],'check',target])
        for treatment,mode,row,provider,tape,core in scripted:
            label = treatment+'-'+mode+'-'+row['id']
            emit(label,clients[treatment],provider,core,mode)
            obs = json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reference,core,tape]))
            report['reference'].append(dict(graph=treatment,mode=mode,id=row['id'],observed=obs));save()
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
                    run(label+'-cc-O'+opt,[args.cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',c,PRIOR/'writer_actor.c',HOST,'-o',binary]);register(binary)
                    for row in rows_by_client[treatment.rsplit('-',1)[1]]:
                        obs=json.loads(run(label+'-O'+opt+'-'+row['id'],[binary,row['actor_scenario'],*row['inputs']]))
                        report['native'].append(dict(graph=treatment,mode=mode,opt=opt,id=row['id'],observed=obs));save()
                        require(exact(obs,row['expected_native']),row['id']+': full NativeJSON differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))),'provider changed')
        require((len(report['reference']),len(report['native']),len(owned))==(48,96,16),'incomplete representative matrix')
        require(len(report['commands'])==310, 'incomplete command matrix')
        exits={str(x):sum(c['exit']==x for c in report['commands']) for x in (0,1,2)}
        require(exits=={'0':294,'1':8,'2':8} and all(c['exit']==c['expected'] for c in report['commands']), 'incomplete control status matrix')
        guard();report.update(status='passed',counts=dict(reference=48,native=96,contexts=6,clients=2,cells=8,executables=16,commands=310),command_exits=exits);code=0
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
