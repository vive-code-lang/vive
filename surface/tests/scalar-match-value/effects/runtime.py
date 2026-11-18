"""Scalar match effects: one scrutinee, one selected arm, guarded continuation.
Reference observes publications only; native compares complete real marker trace.
Existing scalar stamp provider is unchanged; no owning ABI or lifecycle claim.
"""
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

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
BASE=ROOT/'surface/tests/inference/private-numeric-generics'
sys.dont_write_bytecode=True
_spec=importlib.util.spec_from_file_location('_actuals_numeric_helpers',BASE/'check.py')
_helpers=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(_helpers)
require,sha,exact=_helpers.require,_helpers.sha,_helpers.exact
FROZEN=['candidate.vive','control.vive','CASES.json','FEASIBILITY.md','ORIGINS.json']


def decoded(value):
    if isinstance(value,list):return [decoded(v) for v in value]
    if isinstance(value,dict):return {k:decoded(v) for k,v in value.items()}
    if isinstance(value,str) and value.isdecimal():
        number=int(value);require(str(number)==value and 0<=number<2**64,'noncanonical word literal');return number
    return value


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):parser.add_argument('--'+name,required=True)
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],apis={},reference=[],native=[],retired=[]);owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*a):return subprocess.check_output(['git',*a],cwd=ROOT,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(sys.platform.startswith('linux') and all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'Linux absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system CC required outside repository outputs')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ('surfaceCompiler','vive','nativeC','declarations')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        origins=json.loads((HERE/'ORIGINS.json').read_text());refs={n:ROOT/r['path'] for n,r in origins['references'].items()}
        native=refs['native.vive'];reference=refs['reference.vive'];trace=refs['trace.c'];header=refs['trace.h']
        observer=ROOT/'surface/tests/host-ordering/HostReference.lean';host=HERE/'host.c'
        selected=[HERE/n for n in [*FROZEN,'host.c','runtime.py']]+[BASE/'check.py',*refs.values(),observer,ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for p in selected:
            rel=p.relative_to(ROOT).as_posix();require(p.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in FROZEN:
            rel=(HERE/name).relative_to(ROOT).as_posix();require((HERE/name).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen scalar match effects packet differs: '+name)
        for name,identity in origins['references'].items():
            path=refs[name];require(sha(path)==identity['sha256'] and blobs[path.relative_to(ROOT).as_posix()]==identity['git_blob'],'unchanged trace input differs: '+name)
        cases=json.loads((HERE/'CASES.json').read_text());rows=cases['rows'];entries=list(cases['arities'])
        require(len(rows)==4 and entries==['run'] and cases['arities']['run']==2,'four frozen arity2 histories required')
        require([r['inputs'] for r in rows]==[[0,0],[1,0],[0,1],[1,1]] and all(r['entry']=='run' for r in rows),'frozen four-history input matrix differs')
        require(cases['treatments']=={'candidate':'candidate.vive','control':'control.vive'},'exact candidate/control treatments required')
        expected_api=deepcopy(cases['api_literal']);expected_api['fingerprint']=hashlib.sha256(json.dumps(cases['api_literal'],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        clients={};cells=[]
        for treatment,filename in cases['treatments'].items():
            directory=out/treatment;directory.mkdir();source=directory/'source.vive';source.write_bytes((HERE/filename).read_bytes());clients[treatment]=source
            for entry in entries:
                group=[r for r in rows if r['entry']==entry]
                for calls in ('inline','shared'):
                    work=directory/entry/calls;work.mkdir(parents=True)
                    (work/'inputs.json').write_text(json.dumps([dict(id=r['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in r['inputs']]) for r in group])+'\n')
                    cells.append((treatment,entry,calls,work,group))
        paths=[*tools.values(),*selected,*clients.values(),*[work/'inputs.json' for _,_,_,work,_ in cells]]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in paths}
        identities={str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in paths}
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def register(p):
            s=p.stat();stats[str(p)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/compiler','surface/tools','surface/vive',*blobs),'guarded tracked source changed')
            for p,value in stats.items():
                s=Path(p).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==value,'tool/input changed: '+p)
        def run(label,argv,expected=0):
            guard();command=list(map(str,argv));start=time.monotonic()
            try:
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row=dict(label=label,argv=command,expected=expected,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-start)
            except subprocess.TimeoutExpired as e:
                def txt(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True;report['commands'].append(dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=txt(e.stdout),stderr=txt(e.stderr),seconds=time.monotonic()-start));save();raise
            report['commands'].append(row);save();require(r.returncode==expected,label+': unexpected exit '+str(r.returncode));guard();return r.stdout
        limits=cases['limits']+['The four existing marker provider/actor files stay byte-identical and the actor is compiled once per ELF; no old writer host/actor is linked.',
          'Marker10 observes the scrutinee effect; marker20/30 observes the selected arm effect; marker40 observes post-join continuation. This finite trace is not a universal native proof.',
          'One missing-grant refusal checks the actual native provider declaring module; successful exports carry that explicit grant.',
          'Tool-source association and cooperative guards are not clean-room build/SDK attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,
          cases=cases,origins=origins,expected_api=expected_api,native_declaring_module=str(native),native_prototype='bool vive_match_effect_run(uint64_t,uint64_t,uint64_t *)',
          expected_counts=dict(commands=71,exit0=70,exit1=1,entry_mode_cells=4,Core_graphs=8,Reference_commands=4,Reference_observations=16,native=32,executables=8),limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,limits=limits);save()
        run('native-provider-Core',[tools['vive'],'check',native]);run('reference-provider-Core',[tools['vive'],'check',reference])
        before=json.loads(run('provider-before',[tools['declarations'],'--snapshot',native]))
        options=['--core-query','compiled','--lake',args.lake]
        for treatment,source in clients.items():
            observed=json.loads(run(treatment+'-API',[ROOT/'surface/vive','api',source,*options,'--core-library',native]))
            report['apis'][treatment]=observed;save();require(exact(observed,expected_api),treatment+': full five-domain/single-entry API differs')
        grant_checked=False
        for treatment,entry,calls,work,group in cells:
            label=treatment+'-'+entry+'-'+calls
            for lane,library in (('reference',reference),('native',native)):
                core=work/(lane+'.vive')
                run(label+'-'+lane+'-emit',[ROOT/'surface/vive','emit-core-export',clients[treatment],*options,'--core-library',library,'--entry',entry,'--calls',calls,'--output',core]);register(core)
                run(label+'-'+lane+'-Core',[tools['vive'],'check',core])
                if lane=='reference':
                    observed=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',observer,core,work/'inputs.json']));require(len(observed)==len(group),'incomplete Reference batch')
                    for literal,obs in zip(group,observed):
                        report['reference'].append(dict(treatment=treatment,entry=entry,calls=calls,id=literal['id'],observed=obs));save()
                        require(obs['id']==literal['id'] and exact({k:obs[k] for k in literal['expected']},literal['expected']),label+': Reference publication differs')
                    continue
                c=work/'native.c'
                c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_match_effect_run','--trust-foreign-module',native]))
                require(re.search(r'bool\s+vive_match_effect_run\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',c.read_text()),'actual arity2 output prototype differs');register(c)
                if not grant_checked:
                    run(label+'-missing-grant',[tools['nativeC'],'export',core,'surface_export','vive_match_effect_run'],expected=1)
                    require('requires host trust for declaring module' in report['commands'][-1]['stderr'],'unrelated missing-grant refusal');grant_checked=True
                for opt in ('0','2'):
                    binary=work/('native-O'+opt);owned.append(binary)
                    run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-I',ROOT/'core/runtime','-I',header.parent,'-include',header,c,trace,host,'-o',binary]);register(binary)
                    for literal in group:
                        obs=json.loads(run(label+'-O'+opt+'-'+literal['id'],[binary,*literal['inputs']]))
                        report['native'].append(dict(treatment=treatment,entry=entry,calls=calls,opt=opt,id=literal['id'],observed=obs));save()
                        require(exact(obs,decoded(literal['native'])),label+': full publication/raw output/trace differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',native]))),'provider before/after differs')
        exits={str(e):sum(r['exit']==e for r in report['commands']) for e in (0,1)}
        require((len(report['commands']),len(report['reference']),len(report['native']),len(owned))==(71,16,32,8) and exits=={'0':70,'1':1},'incomplete actual matrix')
        guard();report.update(status='passed',counts=dict(commands=71,reference=16,native=32,histories=4,entry_mode_cells=4,Core_graphs=8,executables=8),command_exits=exits);code=0
    except Exception as e:report.update(status='failed',failure=str(e))
    finally:
        if report.get('child_timeout'):report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            try:
                for p in owned:
                    if p.is_file():
                        s=p.stat();report['retired'].append(dict(path=str(p),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(p)));p.unlink()
                report['retired_absent']=all(not p.exists() for p in owned)
                require(report['retired_absent'],'owned executable remains after retirement')
                if code==0:require(len(report['retired'])==8,'completed matrix did not retire exactly eight owned ELFs')
            except Exception as e:
                report.update(status='failed',retirement_failure=str(e));code=1
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
