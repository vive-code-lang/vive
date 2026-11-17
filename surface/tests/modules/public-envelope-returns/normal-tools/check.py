"""Replay four actual public-envelope editor snapshots against frozen actor publications."""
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
PUBLIC = HERE.parent
ROOT = HERE.parents[4]
HOST = PUBLIC/'host.c'
ACTORS = ROOT/'surface/tests/modules/public-owning-consumers/argument-domain/CASES.json'
OLD_TABLE_REVISION = '7172ddcf0af734fd5df998a9cc2dc4503ea523d0'
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(name, path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module
    spec.loader.exec_module(module)
    return module


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def exact(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','lake','cc','normal-tools'):
        parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','normal-revision'):
        parser.add_argument('--'+name,required=True)
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],reference=[],native=[],retired=[]);owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(sys.platform.startswith('linux'),'Linux actor required')
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in [args.revision,args.tools_source,args.normal_revision]),'full source pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'revision differs')
        require(all(p.is_absolute() and p.is_file() for p in [args.lake,args.cc]),'absolute Lake/system CC required')
        require(args.normal_tools.is_absolute(),'absolute completed normal-tools directory required')
        normal=args.normal_tools.resolve();nr=json.loads((normal/'report.json').read_text())
        table=json.loads((HERE/'PHASE-PUBLICATIONS.json').read_text());cases=json.loads(ACTORS.read_text())
        require(nr['status']=='passed' and nr['actual_exit']==0 and (normal/'actual.exit').read_text().strip()=='0' and nr['revision']==args.normal_revision and nr['tools_source_declared']=='9d5c39fa4151e58df505fb5544531f21ce1c2600' and args.normal_revision=='be4925d9a1c49a5c070c62ffed8aec879bb6d542','completed normal gate/source differs')
        normal_plan=json.loads((normal/'plan.json').read_text())
        require(nr['packet_revision']==table['packet_revision'] and normal_plan['revision']==args.normal_revision and exact(normal_plan['phase_publications'],table) and exact(normal_plan['protocol'],json.loads((HERE/'PLAN.json').read_text())),'normal report/plan frozen protocol differs')
        require(len(nr['commands'])==39 and sum(c['exit']==0 for c in nr['commands'])==37 and sum(c['exit']==2 for c in nr['commands'])==2 and all(c['exit']==c['expected'] for c in nr['commands']),'normal39 actual expected statuses')
        require(sha(ACTORS)==table['actor_reference']['sha256'] and ROOT/table['actor_reference']['path']==ACTORS,'frozen full actor table differs')
        phases={p['name']:p for p in nr['phases']};names=['before','narrowed-policy-before-client-body-edit','client-a-edited','restored']
        require(len(nr['phases'])==4 and set(phases)==set(names),'four actual saved phases required')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ['vive','nativeC','declarations','surfaceCompiler','packageCore']}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc)
        reference=ROOT/'surface/tests/host-ordering/HostReference.lean'
        tracked=[Path(__file__).resolve(),HERE/'PHASE-PUBLICATIONS.json',HERE/'PLAN.json',HERE/'CONTRACT.md',PUBLIC/'CASES.json',PUBLIC/'ORIGINS.json',PUBLIC/'sources.py',HERE/'run.py',HOST,ACTORS,ROOT/'surface/tests/modules/public-owning-consumers/sources.py',ROOT/'surface/tests/modules/public-owning-contracts/sources.py',ROOT/'surface/authoring/consuming-variants/fused-source.vive',ROOT/'surface/vive',ROOT/'core/lean-toolchain',reference,PRIOR/'model.py',PRIOR/'provider.vive',PRIOR/'writer_actor.c',PRIOR/'writer_actor.h',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        origin=table['publication_origin']
        old_table_bytes=subprocess.check_output(['git','show',OLD_TABLE_REVISION+':'+origin['path']],cwd=ROOT)
        require(hashlib.sha256(old_table_bytes).hexdigest()==origin['sha256'],'historical table Git publication bytes differ')
        old_table=json.loads(old_table_bytes)
        require(old_table['columns']==table['columns'] and old_table['rows']==table['rows'],'sixteen reused literal publications differ')
        blobs={}
        for p in tracked:
            relative=p.relative_to(ROOT).as_posix()
            require(p.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+relative],cwd=ROOT),'tracked source differs: '+relative)
            blobs[relative]=git('rev-parse',args.revision+':'+relative)
        evidence=[normal/'report.json',normal/'plan.json',normal/'actual.exit']
        sources=load('snapshot_public_sources',PUBLIC/'sources.py');contract=load('snapshot_contract_sources',ROOT/'surface/tests/modules/public-owning-contracts/sources.py');model=load('snapshot_writer_model',PRIOR/'model.py')
        snapshots={};associations=[]
        for name in names:
            phase=phases[name];directory=normal/'phases'/name
            recorded={Path(p).name:v for p,v in phase['files'].items()}
            expected={'writer_contract.vive':contract.CONTRACT.encode(),'provider.vive':(PRIOR/'provider.vive').read_bytes(),'client_a.vive':sources.client_source('candidate','a').encode(),'client_b.vive':sources.client_source('candidate','b').encode(),'writer_policy.vive':sources.policy_source('candidate').encode()}
            if name not in ['before','restored']:
                require(expected['writer_policy.vive'].count(b'pub domain Guard = 0..1;')==1,'one frozen policy domain edit required')
                expected['writer_policy.vive']=expected['writer_policy.vive'].replace(b'pub domain Guard = 0..1;',b'pub domain Guard = 0..0;',1)
            if name=='client-a-edited':
                require(expected['client_a.vive'].count(b'p.Guard(gate)')==1,'one frozen client edit required')
                expected['client_a.vive']=expected['client_a.vive'].replace(b'p.Guard(gate)',b'p.Guard(0)',1)
            require(len(recorded)==len(phase['files'])==5 and set(recorded)==set(expected) and set(p.name for p in directory.iterdir())==set(expected),'saved phase file set differs')
            snapshots[name]={}
            for filename,value in expected.items():
                p=directory/filename;require(p.is_file() and not p.is_symlink() and p.read_bytes()==value and p.stat().st_size==recorded[filename]['size'] and sha(p)==recorded[filename]['sha256'],'snapshot recorded bytes/recipe differ: '+name+'/'+filename)
                evidence.append(p);snapshots[name][filename]=p.read_bytes()
            associations.append(dict(phase=name,recorded=phase['files'],directory=str(directory)))
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in [*tools.values(),*tracked,*evidence]}
        identities={str(p):dict(bytes=p.stat().st_size,sha256=sha(p),stat=stats[str(p)]) for p in [*tools.values(),*tracked,*evidence]}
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
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row=dict(label=label,argv=command,expected=expected,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-started)
            except subprocess.TimeoutExpired as error:
                def text(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True;report['commands'].append(dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=text(error.stdout),stderr=text(error.stderr)));save();raise
            report['commands'].append(row);save();require(r.returncode==expected,label+': unexpected exit '+str(r.returncode));guard();return r.stdout
        base={(r['client'],r['actor_scenario']):r for r in cases['rows'] if r['treatment']=='candidate'}
        require(len(base)==4 and set(base)=={(c,s) for c in ['a','b'] for s in [0,4]},'four candidate actor contexts differ')
        require(table['columns']==['phase','client','actor_scenario','ok','words','raw_words'] and all(len(r)==6 for r in table['rows']),'publication columns differ')
        pubs=[dict(zip(table['columns'],r)) for r in table['rows']]
        publication={(r['phase'],r['client'],r['actor_scenario']):r for r in pubs}
        require(len(pubs)==len(publication)==16 and set(publication)=={(p,c,s) for p in names for c in ['a','b'] for s in [0,4]},'sixteen literal phase publications differ')
        graphs={};cells=[];all_steps=[]
        for name in names:
            directory=out/'graphs'/name;directory.mkdir(parents=True)
            for filename,value in snapshots[name].items():
                if filename!='provider.vive':(directory/filename).write_bytes(value)
            graphs[name]=directory
        for name,directory in graphs.items():
            for client in ['a','b']:
                steps=[]
                for scenario in [0,4]:
                    row=deepcopy(base[(client,scenario)])
                    p=publication[(name,client,scenario)];row['expected_reference']={k:deepcopy(p[k]) for k in ['ok','words']};row['expected_reference']['elements_held']=table['expected_reference_projection']['elements_held']
                    row['expected_native']={k:deepcopy(p[k]) for k in ['ok','words','raw_words']};row['expected_native']['actor_ref']=table['actor_reference']['by_scenario'][str(scenario)]
                    require(row['inputs']==table['inputs'],'phase inputs differ')
                    actor=row['expected_native'].pop('actor_ref');row['expected_native']['actor']=deepcopy(cases['native_actors'][actor]);steps.append(row)
                for mode in ['inline','shared']:
                    work=out/'cells'/name/client/mode;work.mkdir(parents=True)
                    cell=dict(id=name+'-'+client+'-'+mode,phase=name,client=client,mode=mode,source=str(directory/('client_'+client+'.vive')),work=str(work),steps=steps);cells.append(cell)
                    for row in steps:
                        study=work/str(row['actor_scenario']);study.mkdir();provider=study/'provider.vive';provider.write_text(model.source(row['actions'],**row['model_flags']))
                        tape=study/'input.json';tape.write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=v) for v in row['inputs']])])+'\n');all_steps.append((cell,row,provider,tape,study/'program.vive'))
        for p in out.rglob('*'):
            if p.is_file():register(p)
        limits=['All four candidate graph phases are actual completed normal-editor snapshots verified against recorded hashes and frozen recipes; no fresh control lane.',
                'Sixteen reused literal publications and two actor stimuli repeat across clients/modes/options, not32 independent histories. Historical publication_origin.source9e6 names the old normal producer; original table bytes are read at7172 Git publication.',
                'Before/restored relay validation and narrowed argument conversion differ; edited A intentionally bypasses Guard(gate). No independent entry marker, caller-callee timing proof or postmatch credit.',
                'Complete NativeJSON actor and scalar/raw/guarded-host observations only; no new actor/ABI, native theorem, allocation counts, cost, fresh full suite or whole-task claim.',
                'Original tracked provider is bound for native execution; snapshot provider copy is evidence only. Selected source/tool guards are not clean-room SDK certification.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,normal_revision=args.normal_revision,normal_tools=str(normal),normal_report_sha256=sha(normal/'report.json'),normal_tools_source_declared=nr['tools_source_declared'],saved_phase_associations=associations,input_blobs=blobs,inputs=identities,cells=cells,phase_publications=table,historical_publication=dict(revision=OLD_TABLE_REVISION,path=origin['path'],sha256=origin['sha256']),native_observer=dict(path=str(HOST),sha256=sha(HOST)),expected_counts=dict(reference=32,native=64,cells=16,executables=32),limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,normal_revision=args.normal_revision,normal_tools_source_declared=nr['tools_source_declared'],native_observer=dict(path=str(HOST),sha256=sha(HOST)),input_blobs=blobs,inputs=identities,limits=limits)
        options=['--entry','run','--core-query','compiled','--lake',args.lake]
        before=json.loads(run('provider-before',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))
        def emit(label,cell,provider,target):
            run(label,[ROOT/'surface/vive','emit-core-export',cell['source'],*options,'--calls',cell['mode'],'--core-library',provider,'--output',target]);register(target);run(label+'-Core',[tools['vive'],'check',target])
        for cell,row,provider,tape,core in all_steps:
            label=cell['id']+'-'+str(row['actor_scenario']);emit(label,cell,provider,core)
            obs=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reference,core,tape]));report['reference'].append(dict(cell=cell['id'],scenario=row['actor_scenario'],observed=obs));save()
            require(len(obs)==1 and obs[0]['id']==row['id'] and exact({k:obs[0][k] for k in ['ok','words','elements_held']},row['expected_reference']),label+': Reference differs')
        for cell in cells:
            label=cell['id'];work=Path(cell['work']);core=work/'native.vive';c=work/'native.c';emit(label+'-native',cell,PRIOR/'provider.vive',core)
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_writer_run','--trust-foreign-module',PRIOR/'provider.vive']))
            require(re.search(r'bool\s+vive_writer_run\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',c.read_text()),'actual scalar C prototype differs');register(c)
            run(label+'-missing-grant',[tools['nativeC'],'export',core,'surface_export','vive_writer_run'],expected=1);require('requires host trust for declaring module' in report['commands'][-1]['stderr'],'unrelated grant refusal')
            for opt in ['0','2']:
                binary=work/('native-O'+opt);owned.append(binary);run(label+'-cc-O'+opt,[args.cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',ROOT/'core/runtime','-I',PRIOR,'-include',PRIOR/'writer_actor.h',c,PRIOR/'writer_actor.c',HOST,'-o',binary]);register(binary)
                for row in cell['steps']:
                    obs=json.loads(run(label+'-O'+opt+'-'+str(row['actor_scenario']),[binary,row['actor_scenario'],*row['inputs']]));report['native'].append(dict(cell=cell['id'],opt=opt,scenario=row['actor_scenario'],observed=obs));save();require(exact(obs,row['expected_native']),label+': entire NativeJSON differs')
        require(exact(before,json.loads(run('provider-after',[tools['declarations'],'--snapshot',PRIOR/'provider.vive']))),'provider changed')
        require((len(report['reference']),len(report['native']),len(owned),len(report['commands']))==(32,64,32,258),'incomplete matrix')
        exits={str(x):sum(c['exit']==x for c in report['commands']) for x in [0,1]}
        require(exits=={'0':242,'1':16},'incomplete expected command status matrix')
        guard();report.update(status='passed',counts=dict(reference=32,native=64,cells=16,executables=32,commands=258),command_exits=exits);code=0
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
