"""Replay frozen nested owning actuals, explicit chains and native order traces."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
PRIOR=ROOT/'surface/tests/resources/buffered-writer/uncertainty'
PUBLIC=ROOT/'surface/tests/modules/public-envelope-returns'
TRACE=HERE/'trace'
PACKET='d99f897a5f85fd579f037844ca513e3c7ec25274'
ORIGINAL_TOOL_BASELINE={'actual_exit': 1, 'tools_source': 'ab122f2fd84175cd4cd53960b325d8ac6f2735c8', 'HEAD': '129ff97213f3ab00d817532e681e375cddb9410e', 'methods': 4, 'errors': 7, 'scope': 'Current lowering/checker edits were unbuilt; this invokes old prebuilt tools. 4 methods: controls and seven semantic neighbors pass; candidate actuals refuse S_RESOURCE named owner, with three subsequent test dictionary/index errors. Not a clean source qualification.', 'directory': '/tmp/vive-owning-call-baseline-20261117', 'summary_sha256': '83e46d5515a49b9f12504b1c73f24448dd424cde3b724aff166c6f5cf0892084', 'log_sha256': '61a7c9c9d378c9a7730fc3daf627d527228b75a87607b6eb17e8af192e646340'}


def require(value,message):
    if not value:raise ValueError(message)


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module
    spec.loader.exec_module(module);return module


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def exact(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source'):parser.add_argument('--'+name,required=True)
    args=parser.parse_args();require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],reference=[],native=[],retired=[],apis={});owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'Linux actor required')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source)),'full source/tool pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source/tool-source differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'absolute Lake/system CC required')
        packet=json.loads((HERE/'CASES.json').read_text());trace=json.loads((TRACE/'CASES.json').read_text());origins=json.loads((HERE/'ORIGINS.json').read_text())
        effects_path=ROOT/packet['existing_effects']['path'];reference=ROOT/'surface/tests/host-ordering/HostReference.lean'
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ('vive','nativeC','declarations','surfaceCompiler','packageCore')};tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        selected=list(dict.fromkeys([Path(__file__).resolve(),*[p for p in HERE.rglob('*') if p.is_file() and p.suffix in ('.json','.py','.md','.vive','.c','.h')],*[ROOT/p for p in origins['input_identities']],ROOT/'surface/authoring/consuming-variants/fused-source.vive',PRIOR/'model.py',reference,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]))
        blobs={}
        for path in selected:
            relative=path.relative_to(ROOT).as_posix();require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+relative],cwd=ROOT),'source differs: '+relative);blobs[relative]=git('rev-parse',args.revision+':'+relative)
        for path in ['CASES.json','CONTRACT.md','ORIGINS.json','NEGATIVES.json','sources.py',*[p.relative_to(HERE).as_posix() for p in TRACE.iterdir() if p.is_file()]]:
            require((HERE/path).read_bytes()==subprocess.check_output(['git','show',PACKET+':'+str((HERE/path).relative_to(ROOT))],cwd=ROOT),'frozen packet differs: '+path)
        for path,value in origins['input_identities'].items():require(sha(ROOT/path)==value['sha256'] and blobs[path]==value['git_blob'],'original input identity differs: '+path)
        require(sha(effects_path)==packet['existing_effects']['sha256']==trace['effects_source']['sha256'] and blobs[effects_path.relative_to(ROOT).as_posix()]==packet['existing_effects']['git_blob']==trace['effects_source']['git_blob'],'exact old complete effects')
        effects={x['id']:x for x in json.loads(effects_path.read_text())['rows']};require(len(packet['rows'])==10 and len({x['id'] for x in packet['rows']})==10 and len(trace['rows'])==4,'frozen row counts')
        sources=load('nested_argument_sources',HERE/'sources.py');model=load('nested_argument_model',PRIOR/'model.py')
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*tools.values(),*selected]}
        identities={str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in [*tools.values(),*selected]}
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def register(p):
            s=p.stat();stats[str(p)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/compiler','surface/tools','surface/vive',*blobs),'guarded source changed')
            for p,info in stats.items():
                s=Path(p).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==info,'tool/input changed: '+p)
        def run(label,argv,expected=0):
            guard();command=list(map(str,argv));started=time.monotonic()
            try:
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                record=dict(label=label,argv=command,expected=expected,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-started)
            except subprocess.TimeoutExpired as e:
                def text(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True;report['commands'].append(dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=text(e.stdout),stderr=text(e.stderr)));save();raise
            report['commands'].append(record);save();require(r.returncode==expected,label+': unexpected exit '+str(r.returncode));guard();return r.stdout
        graphs={};cells=[]
        for cohort,treatment,client in itertools.product(['writer','chain'],['control','candidate'],['a','b']):
            graph=cohort+'-'+treatment+'-'+client;source=sources.materialize(out/'graphs'/graph,repo=ROOT,treatment=treatment,client=client,chain=cohort=='chain');rows=[]
            for q in packet['rows']:
                old=effects[q['effects_id']];value=q['clients'][client];require(q['actor_scenario']==old['actor_scenario'],'actor scenario differs')
                row={k:deepcopy(old[k]) for k in ('actions','model_flags','actor_scenario')};row.update(id=q['id'],effects_id=q['effects_id'],inputs=q['inputs'],expected_reference={k:deepcopy(value[k]) for k in ('ok','words','elements_held')},expected_native={k:deepcopy(value[k]) for k in ('ok','words','raw_words')});row['expected_native']['actor']=deepcopy(old['expected_native']['actor']);rows.append(row)
            graphs[graph]=dict(source=source,cohort=cohort,treatment=treatment,client=client,entry='run',rows=rows)
        for treatment in ['control','candidate']:
            graph='trace-'+treatment;source=sources.materialize_trace(out/'graphs'/graph,repo=ROOT,treatment=treatment);rows=[];old=effects[trace['effects_id']]
            require(old['actor_scenario']==trace['actor_scenario']==0,'trace selects original Clean actor')
            for q in trace['rows']:
                value=q['publication'];row={k:deepcopy(old[k]) for k in ('actions','model_flags','actor_scenario')};row.update(id=q['id'],inputs=q['inputs'],expected_reference={k:deepcopy(value[k]) for k in ('ok','words','elements_held')},expected_native={k:deepcopy(value[k]) for k in ('ok','words','raw_words')});row['expected_native'].update(actor=deepcopy(old['expected_native']['actor']),trace=dict(tags=q['trace'],overflow=False));rows.append(row)
            graphs[graph]=dict(source=source,cohort='trace',treatment=treatment,client=None,entry='trace_run',rows=rows)
        native_trace_provider=out/'trace-native-provider.vive';native_trace_provider.write_bytes((PRIOR/'provider.vive').read_bytes()+b'\n'+(TRACE/'native.vive').read_bytes())
        for graph,g in graphs.items():
            for mode in ['inline','shared']:
                work=out/'cells'/graph/mode;work.mkdir(parents=True);cells.append(dict(id=graph+'-'+mode,graph=graph,mode=mode,work=str(work)))
                for row in g['rows']:
                    study=work/row['id'];study.mkdir();provider=model.source(row['actions'],**row['model_flags'])
                    if g['cohort']=='trace':provider+='\n'+(TRACE/'reference.vive').read_text()
                    (study/'provider.vive').write_text(provider);(study/'input.json').write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']])])+'\n')
        for p in out.rglob('*'):
            if p.is_file():register(p)
        limits=['Writer and chain reuse ten literal contexts/old actor effects; trace four rows are separate controlled ordering observations, not new writer histories.','Reference trace provider is a pure stub; Reference observations make no C-effect trace claim. Native compares exact tags/prefixes/overflowfalse and ENTIRE actor, not a score.','Code64 is refined only at finish selected-field match, not before relay; finite actor terminal counts are not helper-entry/order evidence.','No allocator counts, whole-agent/cost/performance/native theorem or new production ABI/provider authority. Prebuilt stat/hash source association is not clean-room SDK provenance.']
        expected=dict(writer=dict(reference=80,native=160,cells=8,executables=16),chain=dict(reference=80,native=160,cells=8,executables=16),trace=dict(reference=16,native=32,cells=4,executables=8))
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,input_blobs=blobs,inputs=identities,graphs={k:{**g,'source':str(g['source'])} for k,g in graphs.items()},cells=cells,expected_counts=expected,original_tool_baseline=ORIGINAL_TOOL_BASELINE,protocol_chronology='Independent CASES frozen at d99 before implementation; receiver authored during69fc implementation/build, before runtime execution.',limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,input_blobs=blobs,inputs=identities,original_tool_baseline=ORIGINAL_TOOL_BASELINE,limits=limits)
        options=['--core-query','compiled','--lake',args.lake];before=json.loads(run('provider-before',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))
        old_public=json.loads((PUBLIC/'CASES.json').read_text())
        def check_api(actual,want):
            for key in ('module','profile','functions','domains'):require(exact(actual[key],want[key]),'exact API differs: '+key)
            semantic={k:v for k,v in actual.items() if k!='fingerprint'};require(actual['fingerprint']==hashlib.sha256(json.dumps(semantic,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest(),'canonical API fingerprint')
            if 'resources' in want:
                require(set(actual.get('resources',{}))==set(want['resources']) and exact(actual.get('sums',{}),want['sums']) and not any(k in actual for k in want['forbidden_api_keys']) and all(json.dumps(t) not in json.dumps(semantic) for t in want['forbidden_api_types']),'exact policy owning closure')
            else:require(not any(k in actual for k in want['absent']) and not any(k in actual['functions'][next(iter(want['functions']))] for k in want['function_absent']),'scalar API owning exclusions')
        for graph,g in graphs.items():
            if g['cohort']=='trace':continue
            api=json.loads(run(graph+'-api',[ROOT/'surface/vive','api',g['source'],'--entry','run',*options,'--core-library',PRIOR/'provider.vive']));policy=json.loads(run(graph+'-policy-api',[ROOT/'surface/vive','api',g['source'].parent/'writer_policy.vive','--entry','relay',*options,'--core-library',PRIOR/'provider.vive']))
            check_api(api,old_public['client_api'][g['client']]);check_api(policy,old_public['policy_api']['candidate'])
            inspected=json.loads(run(graph+'-context',[ROOT/'surface/vive','edit','inspect',g['source'],'--entry','run','--context',*options,'--core-library',PRIOR/'provider.vive']));require(inspected['validation']=='surface-check-passed' and inspected['context_status']=='checked-signatures' and inspected['revision_scope']=='surface-source-graph-and-core-provider-closure','checked provider context')
            for owner,finalizer in packet['context_finalizers'].items():require(inspected['context']['resources'][owner]['trap_finalizer']==finalizer,'original finalizer origin')
            report['apis'][graph]=dict(client=api,policy=policy);save()
            if g['treatment']=='candidate':
                for mode in ['inline','shared']:
                    rejected=g['source'].parent/('refused-'+mode+'.vive');run(graph+'-'+mode+'-native-entry',[ROOT/'surface/vive','emit-core-export',g['source'].parent/'writer_policy.vive','--entry','relay',*options,'--calls',mode,'--core-library',PRIOR/'provider.vive','--output',rejected],2);require(json.loads(report['commands'][-1]['stderr'])['diagnostic']['code']=='S_ENTRY' and not rejected.exists(),'public owning native-entry refusal')
        def emit(label,g,mode,provider,target):
            run(label,[ROOT/'surface/vive','emit-core-export',g['source'],'--entry',g['entry'],*options,'--calls',mode,'--core-library',provider,'--output',target]);register(target);run(label+'-Core',[tools['vive'],'check',target])
        for cell in cells:
            g=graphs[cell['graph']];work=Path(cell['work']);label=cell['id']
            for row in g['rows']:
                study=work/row['id'];core=study/'program.vive';emit(label+'-'+row['id'],g,cell['mode'],study/'provider.vive',core)
                obs=json.loads(run(label+'-'+row['id']+'-Reference',[args.lake,'env','lean','--run',reference,core,study/'input.json']));report['reference'].append(dict(cohort=g['cohort'],cell=label,id=row['id'],observed=obs));save();require(len(obs)==1 and obs[0]['id']==row['id'] and exact({k:obs[0][k] for k in ('ok','words','elements_held')},row['expected_reference']),'Reference literal/liveness differs')
            traced=g['cohort']=='trace';provider=native_trace_provider if traced else PRIOR/'provider.vive';symbol='vive_trace_run' if traced else 'vive_writer_run';core=work/'native.vive';c=work/'native.c';emit(label+'-native',g,cell['mode'],provider,core)
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export',symbol,'--trust-foreign-module',provider]));register(c)
            count=3 if traced else 4;prototype=r'bool\s+'+symbol+r'\s*\(\s*'+r'\s*,\s*'.join([r'uint64_t\s+\w+']*count+[r'uint64_t\s*\*\s*\w+'])+r'\s*\)\s*\{';require(re.search(prototype,c.read_text()),'actual native C prototype differs')
            run(label+'-missing-grant',[tools['nativeC'],'export',core,'surface_export',symbol],1);require('requires host trust for declaring module' in report['commands'][-1]['stderr'],'specific native trust refusal')
            for opt in ['0','2']:
                binary=work/('native-O'+opt);owned.append(binary);extra=['-I',TRACE,'-include',TRACE/'trace.h',TRACE/'trace.c'] if traced else []
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',*extra,c,PRIOR/'writer_actor.c',TRACE/'host.c' if traced else PUBLIC/'host.c','-o',binary]);register(binary)
                for row in g['rows']:
                    argv=[binary,*row['inputs']] if traced else [binary,row['actor_scenario'],*row['inputs']];obs=json.loads(run(label+'-O'+opt+'-'+row['id'],argv));report['native'].append(dict(cohort=g['cohort'],cell=label,opt=opt,id=row['id'],observed=obs));save();require(exact(obs,row['expected_native']),'entire NativeJSON/trace/publication differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))),'original provider changed')
        for cohort,want in expected.items():require(sum(x['cohort']==cohort for x in report['reference'])==want['reference'] and sum(x['cohort']==cohort for x in report['native'])==want['native'],'incomplete '+cohort+' cohort')
        require(len(owned)==40 and len(report['commands'])==1034,'incomplete native/command matrix')
        exits={str(v):sum(c['exit']==v for c in report['commands']) for v in [0,1,2]};require(exits=={'0':1006,'1':20,'2':8},'incomplete actual status matrix')
        guard();report.update(status='passed',counts=expected,total=dict(reference=176,native=352,cells=20,executables=40,commands=1034),command_exits=exits);code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for p in owned:
                if p.is_file():
                    s=p.stat();report['retired'].append(dict(path=str(p),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(p)));p.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ['status','failure','counts','total']}));return code


if __name__=='__main__':raise SystemExit(main())
