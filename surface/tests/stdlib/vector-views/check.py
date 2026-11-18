"""Word-vector scoped resource-view replay; prepare only unless --execute."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True

def require(value, message):
    if not value: raise RuntimeError(message)

def identity(path):
    data = path.read_bytes()
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())

def stamp(path):
    s = path.stat()
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('root', 'output', 'lake', 'cc'): parser.add_argument('--'+name, type=Path, required=True)
    for name in ('revision', 'tools-source', 'packet-revision'): parser.add_argument('--'+name, required=True)
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args(); root = args.root.resolve(); core = root/'core'; here = root/'surface/tests/stdlib/vector-views'; out = args.output.resolve()
    require(args.output.is_absolute() and out != Path('/tmp') and out.is_relative_to('/tmp'), 'fresh absolute /tmp child required')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], apis={}, reference=[], native=[], source_maps=[], retired=[]); owned=[]; code=1
    def save():
        temp=out/'report.tmp'; temp.write_text(json.dumps(report, indent=2)+'\n'); temp.replace(out/'report.json')
    def git(*argv): return subprocess.check_output(['git', *argv], cwd=root, text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)), 'full Git pins required')
        require(git('rev-parse','HEAD') == args.revision and git('rev-parse',args.tools_source) == args.tools_source, 'source/tool pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)), 'absolute Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(root), 'system CC must be outside repository outputs')
        names=git('ls-tree','-r','--name-only',args.packet_revision,'--',str(here.relative_to(root))).splitlines()
        required=['control/application.vive','control/std/vector.vive','candidate/application.vive','candidate/std/vector.vive','CASES.json','INPUTS.json','observer.c']
        require({str((here/n).relative_to(root)) for n in required}.issubset(names),'complete frozen view packet required')
        for rel in names:require((root/rel).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=root),'frozen input changed: '+rel)
        data=json.loads((here/'CASES.json').read_text());main_rows=data['cases'];guards=data['guard_controls'];rows=main_rows+guards
        require(data['schema']=='vector-resource-view-cases-1' and len(main_rows)==6 and len(guards)==1 and len({r['id'] for r in rows})==7,'six main histories plus separate raw control required')
        require(data['treatments']==dict(control='control/application.vive',candidate='candidate/application.vive') and data['provider']=='core/std/vector_transfer.vive' and data['reference']=='surface/tests/collections/vector/Reference.lean' and data['observer']=='observer.c' and data['native_symbol']=='vive_vector' and data['entry']=='run','exact providers/module/observer contract differs')
        frozen=json.loads((here/'INPUTS.json').read_text());require(frozen['schema']=='vector-resource-view-source-inputs-1','frozen source manifest required')
        for rel,digest in frozen['source_files'].items():require(identity(here/rel)['sha256']==digest,'frozen treatment source changed: '+rel)
        require(identity(here/'observer.c')['sha256']==frozen['observer_sha256'] and identity(here/'CASES.json')['sha256']==frozen['cases_sha256'],'frozen observer/manual data changed')
        original_observer=root/'surface/tests/collections/vector/observer.c'
        require(identity(original_observer)['sha256']==frozen['original_growth_observer_sha256']=='37812484fe7c16801434cda4c21a418d681e7b69f7b8b666e044ce50f2f5f526','original growth observer changed')
        base=subprocess.check_output(['git','show',frozen['production_base_revision']+':surface/std/vector.vive'],cwd=root)
        require(hashlib.sha256(base).hexdigest()==frozen['production_base_sha256']=='22f45f3bab4c0c3c9e541bc1779c395f18b9832a5948f0f20c15f1a15954a1b5','base production module differs')
        require(all((here/rel).read_bytes().startswith(base) for rel in ['control/std/vector.vive','candidate/std/vector.vive']),'treatments do not preserve production prefix')
        api=dict(profile='scalar-0',module='vector_view_client',functions={'run':dict(parameters=[['mode','vector_view_client.Mode'],['first','vector_view_client.Item'],['second','vector_view_client.Item'],['raw','Bool']],result='vector_view_client.Report')},domains={'vector_view_client.Mode':[0,5],'vector_view_client.Item':[0,63],'vector_view_client.Code':[0,1099511627775]},sums={'vector_view_client.Report':[['Complete',['vector_view_client.Code']*3],['OpenRefused',[]],['OperationRefused',[]]]})
        wire_spec=importlib.util.spec_from_file_location('_vector_view_wire',root/'surface/tools/json_wire.py');wire=importlib.util.module_from_spec(wire_spec);wire_spec.loader.exec_module(wire);api=wire.encode(api)
        api['fingerprint']=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        tools={n:core/'.lake/build/bin'/n for n in ('vive','nativeC','surfaceCompiler','declarations')}; tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        tracked=git('ls-files','core','surface/compiler','surface/tools','surface/vive',str(here.relative_to(root)),str(Path(data['reference'])),str((here/data['observer']).relative_to(root))).splitlines()
        sources=[root/n for n in tracked if Path(n).suffix in ('.lean','.vive','.py','.h') or n in names or n.endswith(('lean-toolchain','surface/vive'))]
        require(not git('diff','--name-only',args.tools_source,'--','core/Vive','core/std','core/runtime'), 'current compiler/library differs from declared tool source')
        require(not git('diff','--name-only','HEAD','--',*[str(p.relative_to(root)) for p in sources]), 'selected tracked source is dirty')
        watched=list(dict.fromkeys([*sources,here/data['observer'],original_observer,*tools.values(),Path(__file__).resolve()])); stats={p:stamp(p) for p in watched}
        inputs={str(p):identity(p) for p in watched}
        def guard():
            require(git('rev-parse','HEAD')==args.revision, 'HEAD changed')
            require(all(stamp(p)==old for p,old in stats.items()), 'Source/tool/generated input changed')
        def register(path): stats[path]=stamp(path)
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
        def run(label,argv,stdin=None):
            guard(); command=list(map(str,argv)); started=time.monotonic()
            with subprocess.Popen(command,cwd=core,env=env,stdin=subprocess.PIPE if stdin is not None else None,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                interrupted=None
                try: stdout,stderr=child.communicate(input=stdin,timeout=600)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    interrupted=type(error).__name__
                    try: os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError: pass
                    stdout,stderr=child.communicate()
            row=dict(label=label,argv=command,cwd=str(core),expected_exit=0,exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-started,interrupted=interrupted)
            report['commands'].append(row); (out/(label+'.stdout')).write_text(stdout); (out/(label+'.stderr')).write_text(stderr); save()
            require(not interrupted and child.returncode==0,label+': actual exit '+str(child.returncode)); guard(); return stdout
        plan=dict(source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_identities=inputs,cases=data,api_literal=api,input_manifest=frozen,forecast=dict(commands=36,Reference=28,native=56,main_Reference=24,guard_Reference=4,main_native=48,guard_native=8,maps=4,ELFs=8),limits=['Six independent main histories plus one separate Count0 provider-result guard repeat across matched treatments/call modes/O0O2. Guard observations are not a seventh main history. vector_len always succeeds: runtime ordinary Err is UNEXECUTED.','Reference observes values/custody/attempts. New observer prints actual raw outputs and free callbacks with allocation identities/bytes including NULL, not logical Source owner count. Exact producer/finalizer mappings and actual Core admission establish checked custody/loan closure separately.','Cooperative Source/tool pins are not a compiled-freshness or SDK attestation. No performance, size, token, native theorem or whole-agent claim.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n'); report.update(status='prepared',source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,plan=plan); save()
        if not args.execute: code=0; return code
        report['status']='running';save(); provider=root/data['provider']; reference=root/data['reference']; observer=here/data['observer']
        stdin=''.join(' '.join(map(str,r['inputs']+[r['deny_allocation']]))+'\n' for r in rows)
        options=['--entry','run','--core-library',provider,'--core-query','compiled','--lake',args.lake]
        for treatment,filename in data['treatments'].items():
            folder=out/'sources'/treatment;(folder/'std').mkdir(parents=True);source=folder/'application.vive'
            for original in (here/filename).parent.rglob('*.vive'):
                copied=folder/original.relative_to((here/filename).parent);copied.parent.mkdir(parents=True,exist_ok=True);copied.write_bytes(original.read_bytes());register(copied)
            checked=json.loads(run(treatment+'-Source',[root/'surface/vive','check',source,*options[2:]]));require(checked['status']=='checked','Source did not admit')
            actual=json.loads(run(treatment+'-API',[root/'surface/vive','api',source,*options]));report['apis'][treatment]=actual;save();require(actual==api,'entire Source-rule selected API differs')
            for calls in ('inline','shared'):
                label=treatment+'-'+calls;directory=out/label;directory.mkdir();program=directory/'program.vive';mapping=directory/'program.map.json'
                run(label+'-emit',[root/'surface/vive','emit-core-export',source,*options,'--calls',calls,'--output',program,'--map',mapping]);register(program);register(mapping)
                mapped=json.loads(mapping.read_text());require(mapped['source']==source.name and mapped['mappings'],'empty/wrong source map');lines=program.read_text().splitlines()
                require(all(0<r['core_line']<=len(lines) and r['line']>0 and r['column']>0 for r in mapped['mappings']),'invalid actual Source map positions');report['source_maps'].append(dict(treatment=treatment,calls=calls,observed=mapped));save()
                run(label+'-Core',[tools['vive'],'check',program])
                actuals=[json.loads(line) for line in run(label+'-Reference',[args.lake,'env','lean','--run',reference,program,*[','.join(map(str,r['inputs']))+'/'+str(r['deny_allocation']) for r in rows]]).splitlines()]
                require(len(actuals)==len(rows),'Reference batch incomplete')
                for literal,actual in zip(rows,actuals):
                    report['reference'].append(dict(treatment=treatment,calls=calls,id=literal['id'],guard_control=literal in guards,observed=actual));save();require(actual==literal['reference_expected'],'full independent Reference tuple differs')
                unit=directory/'unit.c';unit.write_text(run(label+'-native-export',[tools['nativeC'],'export',program,'surface_export','vive_vector']));register(unit)
                require(re.search(r'bool\s+vive_vector\s*\(\s*(?:uint64_t\s+\w+\s*,\s*){4}(?:uint64_t\s*\*\s*\w+\s*,\s*){3}uint64_t\s*\*\s*\w+\s*\)\s*\{',unit.read_text()),'actual native definition is not four inputs/four output pointers')
                host=directory/'observer.c';host.write_bytes(observer.read_bytes());register(host);require(host.read_bytes()==observer.read_bytes(),'original physical observer changed')
                for opt in ('0','2'):
                    binary=directory/('observe-O'+opt);owned.append(binary)
                    run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',core/'runtime',host,'-o',binary]);register(binary)
                    actuals=[json.loads(line) for line in run(label+'-native-O'+opt,[binary],stdin=stdin).splitlines()];require(len(actuals)==len(rows),'native batch incomplete')
                    for literal,actual in zip(rows,actuals):
                        report['native'].append(dict(treatment=treatment,calls=calls,opt=opt,id=literal['id'],guard_control=literal in guards,observed=actual));save();require(actual==literal['expected'],'full native raw/value/request/free-callback/live tuple differs')
        guard();require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(36,28,56,4,8),'matrix incomplete')
        report.update(status='passed',counts=dict(commands=36,Reference=28,native=56,main_Reference=24,guard_Reference=4,main_native=48,guard_native=8,maps=4,ELFs=8));code=0
    except (Exception,KeyboardInterrupt) as error: report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            try:
                for path in owned:
                    require(path.is_file() and path.resolve().is_relative_to(out) and not path.is_symlink(),'owned output boundary changed');s=path.stat();report['retired'].append(dict(path=str(path),allocated_bytes=s.st_blocks*512,**identity(path)));path.unlink()
                report['retired_absent']=all(not p.exists() for p in owned);require(report['retired_absent'],'owned ELF remains')
            except Exception as error: report.update(status='failed',retirement_failure=str(error));code=1
        elif owned: report['retained_outputs']=[str(p) for p in owned if p.exists()]
        save();(out/'actual.exit').write_text(str(code)+'\n');(out/'summary.json').write_text(json.dumps(dict(status=report['status'],actual_exit=code,counts=report.get('counts'),retired_absent=report.get('retired_absent')),indent=2)+'\n');print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}))
    return code

if __name__=='__main__': raise SystemExit(main())
