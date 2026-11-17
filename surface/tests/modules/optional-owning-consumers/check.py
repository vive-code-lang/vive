"""Observe two Result words for frozen potentially-owning Delivery consumers."""
import argparse
import _ctypes
import ctypes as c
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
PROVIDER=ROOT/'surface/tests/libraries/variant-results/provider.vive'
U=c.c_uint64
CANARIES=(1234605616436508552,9833440827789222417)


def require(value,message):
    if not value:raise ValueError(message)


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec)
    sys.modules[name]=module;spec.loader.exec_module(module);return module


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def exact(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)


class Guarded(c.Structure):
    _fields_=[('before',U),('value',U),('after',U)]


def prototype(path):
    match=re.search(r'(?m)^\s*bool\s+vive_result\s*\(([^)]*)\)\s*\{',path.read_text())
    require(match is not None,'missing actual bool two-word wrapper')
    args=[x.strip() for x in match.group(1).split(',')]
    kinds=[r'uint64_t\s+[A-Za-z_]\w*']*2+[r'uint64_t\s*\*\s*[A-Za-z_]\w*']*2
    require(len(args)==4 and all(re.fullmatch(k,a) for k,a in zip(kinds,args)),'unexpected actual two-word Result ABI')
    return match.group(0)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['output','lake','cc']:parser.add_argument('--'+name,type=Path,required=True)
    for name in ['revision','tools-source']:parser.add_argument('--'+name,required=True)
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],reference=[],native=[],retired=[],public_apis={},prototypes={},closed_libraries=[]);owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'Linux native libraries required')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in [args.revision,args.tools_source]),'full source/tool pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'revision differs')
        require(all(p.is_absolute() and p.is_file() for p in [args.lake,args.cc]),'absolute Lake/system CC required')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ['vive','nativeC','declarations','surfaceCompiler','packageCore']}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        reference=ROOT/'surface/tests/host-ordering/HostReference.lean'
        tracked=[Path(__file__).resolve(),HERE/'sources.py',HERE/'public.py',HERE/'CASES.json',HERE/'CONTRACT.md',HERE/'SHA256.json',HERE/'ORIGINS.json',PROVIDER,PROVIDER.with_name('owners.vive'),PROVIDER.with_name('check.py'),reference,ROOT/'surface/vive',ROOT/'core/lean-toolchain',ROOT/'core/std/btree_set.vive',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for p in tracked:
            relative=p.relative_to(ROOT).as_posix();require(p.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+relative],cwd=ROOT),'tracked input differs: '+relative);blobs[relative]=git('rev-parse',args.revision+':'+relative)
        origins=json.loads((HERE/'ORIGINS.json').read_text())
        for relative,identity in origins['files'].items():require(sha(ROOT/relative)==identity['sha256'] and blobs[relative]==identity['git_blob'],'original provider/fixture changed')
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*tools.values(),*tracked]}
        identities={str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in [*tools.values(),*tracked]}
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def register(p):
            s=p.stat();stats[str(p)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/tools','surface/vive',*blobs),'guarded source changed')
            for p,identity in stats.items():
                s=Path(p).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==identity,'tool/input changed: '+p)
        def run(label,argv,expected=0):
            guard();command=list(map(str,argv));started=time.monotonic()
            try:
                result=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row=dict(label=label,argv=command,expected=expected,exit=result.returncode,stdout=result.stdout,stderr=result.stderr,seconds=time.monotonic()-started)
            except subprocess.TimeoutExpired as error:
                def text(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True;report['commands'].append(dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=text(error.stdout),stderr=text(error.stderr)));save();raise
            report['commands'].append(row);save();require(result.returncode==expected,label+': unexpected exit '+str(result.returncode));guard();return result.stdout
        packet=json.loads((HERE/'CASES.json').read_text());rows=packet['rows']
        require(len(rows)==14 and len({r['id'] for r in rows})==14 and packet['native_output_initial']==[65261,65261],'frozen fourteen contexts/two sentinels differ')
        require(sha(HERE/'CASES.json')==json.loads((HERE/'SHA256.json').read_text())['CASES.json'],'frozen CASES changed')
        sources=load('optional_owner_sources',HERE/'sources.py');public=load('optional_owner_public',HERE/'public.py');cells=[];graphs=[]
        for visibility in ['private','public']:
            for treatment in ['control','candidate']:
                for placement in ['before','after']:
                    for bad in [False,True]:
                        label='-'.join([visibility,treatment,placement,'narrow' if bad else 'normal']);directory=out/'graphs'/label
                        source=sources.materialize(directory,repo=ROOT,treatment=treatment,placement=placement,bad_scalar=bad)
                        if visibility=='public':source.write_text(public.expose(source.read_text()))
                        selected=[r for r in rows if r['placement']==placement and r['bad_scalar']==bad];require(selected,'missing literal group')
                        graphs.append(dict(id=label,source=str(source),visibility=visibility,treatment=treatment,placement=placement,bad_scalar=bad))
                        for mode in ['inline','shared']:
                            work=out/'cells'/label/mode;work.mkdir(parents=True);tape=work/'input.json';tape.write_text(json.dumps([dict(id=r['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in r['inputs']]) for r in selected])+'\n')
                            cells.append(dict(id=label+'-'+mode,source=str(source),mode=mode,work=str(work),tape=str(tape),rows=selected))
        for p in out.rglob('*'):
            if p.is_file():register(p)
        limits=['Fourteen placement/refinement contexts reuse four original inputs plus additive no-owner traps/narrow Value control; visibility/treatment/call/optimization repetitions are not new independent histories.','Reference observes both Result words and held0. Native observes both output words/raw0xfeed sentinels and canaries only, not allocation/free/finalizer counts or OS/file events.','Semantic_obligation states required custody policy, not an observed exact-native terminal count. Narrow Value0..6 changes Source input/result/API refinement, not physical provider.','Original real provider and selective actual Core Delivery mapping used unchanged. No packed256*tag+value Reference shortcut, new actor, owning native ABI, theorem, performance or cost claim.','Selected tool/source guards and declared source are not a clean-room/full SDK certification.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,input_blobs=blobs,inputs=identities,graphs=graphs,cells=cells,expected_counts=dict(reference=112,native=224,cells=32,libraries=64,commands=206),native_output_initial=packet['native_output_initial'],canaries=CANARIES,limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,input_blobs=blobs,inputs=identities,limits=limits,native_finalizer_calls=None,native_alloc_free_counts=None,OS_observations=None)
        options=['--core-library',PROVIDER,'--core-query','compiled','--lake',args.lake]
        query=[ROOT/'surface/vive','core-api',PROVIDER,'--select','issue','--core-query','compiled','--lake',args.lake]
        before=json.loads(run('Delivery-CoreAPI-before',query));types={n['name']:n for n in before['nominals']}
        require(set(types)=={'Ticket','Delivery'} and types['Ticket']['resource'] and not types['Ticket']['hostOwned'] and not types['Ticket']['constructible'] and not types['Delivery']['constructible'],'actual ordinary Ticket/Delivery mapping differs')
        require(exact(types['Delivery']['alternatives'],[dict(name='Empty',payload=[]),dict(name='Granted',payload=[dict(kind='nominal',name='Ticket',arguments=[])]),dict(name='Denied',payload=[dict(kind='word')])]),'actual optional-owner Delivery arms differ');report['core_api_before']=before;save()
        for graph in graphs:
            if graph['visibility']!='public' or graph['treatment']!='candidate':continue
            api=json.loads(run(graph['id']+'-finish-api',[ROOT/'surface/vive','api',graph['source'],'--entry','finish',*options]));fn=api['functions']['finish']
            require(fn['parameters']==[['held','tickets.Delivery'],['number','tickets.Value']] and fn['result']=={'Result':['tickets.Value','tickets.Code']} and fn['surface_only'] and fn['access']=={'held':'take'},'exact public optional-owner signature differs')
            require(set(api['resources'])=={'tickets.Ticket'} and api['sums']['tickets.Delivery']==[['Empty',[]],['Granted',['tickets.Ticket']],['Denied',['tickets.Value']]],'public optional owner closure differs');report['public_apis'][graph['id']]=api;save()
            for mode in ['inline','shared']:
                refused=Path(graph['source']).parent/('finish-refused-'+mode+'.vive');run(graph['id']+'-'+mode+'-finish-native-entry',[ROOT/'surface/vive','emit-core-export',graph['source'],'--entry','finish','--calls',mode,*options,'--output',refused],expected=2)
                require(json.loads(report['commands'][-1]['stderr'])['diagnostic']['code']=='S_ENTRY' and not refused.exists(),'owning public helper native entry not refused')
        for cell in cells:
            label=cell['id'];work=Path(cell['work']);core=work/'program.vive';module=work/'native.c'
            run(label+'-Surface',[ROOT/'surface/vive','emit-core-export',cell['source'],'--entry','receive','--calls',cell['mode'],*options,'--output',core]);register(core);run(label+'-Core',[tools['vive'],'check',core])
            observed=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reference,core,cell['tape']]))
            require(len(observed)==len(cell['rows']) and {o['id'] for o in observed}=={r['id'] for r in cell['rows']},'Reference row IDs differ')
            for row in cell['rows']:
                o=next(o for o in observed if o['id']==row['id']);report['reference'].append(dict(cell=label,id=row['id'],observed=o));save();require(exact({k:o[k] for k in ['ok','words','elements_held']},row['expected_reference']),label+': full Reference words differ')
            module.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_result']));report['prototypes'][label]=prototype(module);register(module);save()
            for opt in ['0','2']:
                library_path=work/('native-O'+opt+'.so');owned.append(library_path);run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-shared','-fPIC','-I',ROOT/'core/runtime',module,'-o',library_path]);register(library_path)
                library=c.CDLL(str(library_path));fn=library.vive_result;fn.argtypes=[U,U,c.POINTER(U),c.POINTER(U)];fn.restype=c.c_bool
                try:
                    for row in cell['rows']:
                        guard();outputs=[Guarded(CANARIES[0],v,CANARIES[1]) for v in packet['native_output_initial']];pointers=[c.cast(c.byref(o,Guarded.value.offset),c.POINTER(U)) for o in outputs]
                        ok=bool(fn(*row['inputs'],*pointers));values=[int(o.value) for o in outputs];guards=[[int(o.before),int(o.after)] for o in outputs];observation=dict(ok=ok,words=values if ok else [],raw_words=values,output_guards=guards,input_memory_claim=None)
                        report['native'].append(dict(cell=label,opt=opt,id=row['id'],observed=observation,call_kind='ctypes'));save();require(exact({k:observation[k] for k in ['ok','words','raw_words']},row['expected_native']) and guards==[list(CANARIES)]*2,label+': two native words/sentinels/canaries differ');guard()
                finally:
                    fn=None;_ctypes.dlclose(library._handle);library._handle=0;report['closed_libraries'].append(str(library_path));save()
        after=json.loads(run('Delivery-CoreAPI-after',query));require(exact(before,after),'actual provider interface changed');report['core_api_after']=after
        require((len(report['reference']),len(report['native']),len(owned),len(report['closed_libraries']),len(report['commands']))==(112,224,64,64,206),'incomplete optional-owner matrix')
        exits={str(v):sum(c['exit']==v for c in report['commands']) for v in [0,2]};require(exits=={'0':198,'2':8},'incomplete public native-entry control matrix')
        guard();report.update(status='passed',counts=dict(reference=112,native=224,cells=32,libraries=64,commands=206),command_exits=exits);code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for p in owned:
                if p.is_file():
                    s=p.stat();report['retired'].append(dict(path=str(p),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(p)));p.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ['status','failure','counts']}));return code


if __name__=='__main__':raise SystemExit(main())
