"""Production Bool queries over exact reused normal search histories; refusal supplement separate; prepare only unless --execute."""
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
    args = parser.parse_args(); root = args.root.resolve(); core = root/'core'; here = root/'surface/tests/stdlib/vector-bool-queries'; out = args.output.resolve()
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
        required=['control/application.vive','candidate/application.vive','control/std/vector.vive','candidate/std/vector.vive','CASES.json','REUSE.json','INPUTS.json']
        require({str((here/n).relative_to(root)) for n in required}.issubset(names),'complete frozen view packet required')
        for rel in names:require((root/rel).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=root),'frozen input changed: '+rel)
        data=json.loads((here/'CASES.json').read_text());rows=data['cases']
        require(data['schema']=='std-vector-bool-query-cases-1' and len(rows)==8 and len({r['id'] for r in rows})==8,'eight reused original find histories required')
        require(data['treatments']==dict(control='control/application.vive',candidate='candidate/application.vive') and data['provider']=='core/std/vector_transfer.vive' and data['reference']=='surface/tests/collections/vector/Reference.lean' and data['observer']=='surface/tests/stdlib/vector-views/observer.c' and data['native_symbol']=='vive_vector' and data['entry']=='run','exact producer/model/observer contract differs')
        frozen=json.loads((here/'INPUTS.json').read_text());require(frozen['schema']=='std-vector-bool-query-source-inputs-1','frozen source manifest required')
        for rel,digest in frozen['source_files'].items():require(identity(here/rel)['sha256']==digest,'frozen treatment source changed: '+rel)
        for rel,digest in frozen['dependencies'].items():require(identity(root/rel)['sha256']==digest,'producer/model/physical observer changed: '+rel)
        original_observer=root/'surface/tests/stdlib/vector-views/observer.c'
        require(identity(original_observer)['sha256']=='c759dc88a7098866207a40c90a973becd7b38436f73dcc3ec6991eecd637712c','original growth/free observer changed')
        oldbytes=subprocess.check_output(['git','show',frozen['reuse_packet']+':'+frozen['old_case_path']],cwd=root)
        require(hashlib.sha256(oldbytes).hexdigest()==frozen['old_case_sha256'],'original frozen find case packet differs')
        require((root/frozen['old_case_path']).read_bytes()==oldbytes,'original maintained find packet changed')
        require(data['cases']==json.loads(oldbytes)['cases'],'original full find case objects changed')
        reuse=json.loads((here/'REUSE.json').read_text());require((reuse['reused_histories'],reuse['new_independent_histories'])==(8,0),'reuse metadata changed')
        original_application=subprocess.check_output(['git','show',frozen['reuse_packet']+':'+str(Path(frozen['old_case_path']).with_name('application.vive'))],cwd=root)
        require((here/'control/application.vive').read_bytes()==original_application,'control caller must remain exact original find application')
        production=root/frozen['production_path']
        require(frozen['production_path']=='surface/std/vector.vive' and identity(production)['sha256']==frozen['production_candidate_sha256'] and production.read_bytes()==(here/'candidate/std/vector.vive').read_bytes(),'actual production module must match frozen candidate')
        original_production=subprocess.check_output(['git','show',frozen['production_control_revision']+':'+frozen['production_path']],cwd=root)
        require(hashlib.sha256(original_production).hexdigest()==frozen['production_control_sha256'] and original_production==(here/'control/std/vector.vive').read_bytes(),'control differs from original production source pin')
        require(args.tools_source==frozen['compiler_tools_source'],'Source-only delivery must reuse declared unchanged compiler tools')
        require(production.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+frozen['production_path']],cwd=root),'production candidate must be committed before execution')
        api=dict(profile='scalar-0',module='vector_find_client',functions={'run':dict(parameters=[['mode','vector_find_client.Mode'],['key','vector_find_client.Word'],['first','vector_find_client.Word'],['second','vector_find_client.Word']],result='vector_find_client.Report')},domains={'vector_find_client.Mode':[0,7],'vector_find_client.Word':[0,18446744073709551615],'std.vector.Count':[0,18446744073709551615],'std.vector.Value':[0,18446744073709551615]},sums={'vector_find_client.Report':[['Hit',['std.vector.Count','std.vector.Count','std.vector.Value']],['Absent',['std.vector.Count','std.vector.Value']],['ReadFailed',[]],['OpenRefused',[]],['OperationRefused',[]],['Invalid',[]]]})
        wire_spec=importlib.util.spec_from_file_location('_vector_bool_query_wire',root/'surface/tools/json_wire.py');wire=importlib.util.module_from_spec(wire_spec);wire_spec.loader.exec_module(wire);api=wire.encode(api)
        api['fingerprint']=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        tools={n:core/'.lake/build/bin'/n for n in ('vive','nativeC','surfaceCompiler','declarations')}; tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        tracked=git('ls-files','core','surface/compiler','surface/tools','surface/vive',str(here.relative_to(root)),str(Path(data['reference'])),str(data['observer'])).splitlines()
        sources=[root/n for n in tracked if Path(n).suffix in ('.lean','.vive','.py','.h') or n in names or n.endswith(('lean-toolchain','surface/vive'))]
        require(not git('diff','--name-only',args.tools_source,'--','core/Vive','core/std','core/runtime'), 'current compiler/library differs from declared tool source')
        require(not git('diff','--name-only','HEAD','--',*[str(p.relative_to(root)) for p in sources]), 'selected tracked source is dirty')
        watched=list(dict.fromkeys([*sources,production,root/data['observer'],original_observer,*tools.values(),Path(__file__).resolve()])); stats={p:stamp(p) for p in watched}
        inputs={str(p):identity(p) for p in watched}
        def guard():
            require(git('rev-parse','HEAD')==args.revision, 'HEAD changed')
            require(all(stamp(p)==old for p,old in stats.items()), 'Source/tool/generated input changed')
        def register(path): stats[path]=stamp(path)
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',ASAN_OPTIONS='detect_leaks=1:abort_on_error=1',UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1',PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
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
        plan=dict(source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_identities=inputs,cases=data,api_literal=api,input_manifest=frozen,forecast=dict(commands=44,Reference=32,native=96,maps=4,ELFs=12),limits=['Eight exact REUSED NORMAL vector-find histories, ZERO new independent normal inputs, exercise contains/is_empty through crosschecks against existing find/len. All old case objects and public root API remain unchanged. The separate actual-Core refusal supplement is not run or counted here; this normal matrix has zero native-refusal observations. Unchanged tools/Core require no rebuild.','Existing Reference and unchanged c759 observe actual scalar values/custody/attempts and complete native raw/request/free/live tuples. Physical frees alone are not a general loan theorem; admitted Core and explicit Source negatives establish modeled parent/loan/adapter restrictions separately.','Cooperative Source/tool pins are not a compiled-freshness or SDK attestation. No performance, size, token, native theorem or whole-agent claim.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n'); report.update(status='prepared',source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,plan=plan); save()
        if not args.execute: code=0; return code
        report['status']='running';save(); provider=root/data['provider']; reference=root/data['reference']; observer=root/data['observer']
        stdin=''.join(' '.join(map(str,r['inputs']+[r['deny_allocation']]))+'\n' for r in rows)
        options=['--entry','run','--core-library',provider,'--core-query','compiled','--lake',args.lake]
        sanitizers=[]
        for treatment,filename in data['treatments'].items():
            folder=out/'sources'/treatment;(folder/'std').mkdir(parents=True);source=folder/'application.vive'
            for name in ('application.vive','std/vector.vive'):
                copied=folder/name;copied.write_bytes(((here/filename).parent/name).read_bytes());register(copied)
            checked=json.loads(run(treatment+'-Source',[root/'surface/vive','check',source,*options[2:]]));require(checked['status']=='checked','Source did not admit')
            actual=json.loads(run(treatment+'-API',[root/'surface/vive','api',source,*options]));report['apis'][treatment]=actual;save();require(actual==api,'entire Source-rule selected API differs')
            for calls in ('inline','shared'):
                label=treatment+'-'+calls;directory=out/label;directory.mkdir();program=directory/'program.vive';mapping=directory/'program.map.json'
                run(label+'-emit',[root/'surface/vive','emit-core-export',source,*options,'--calls',calls,'--output',program,'--map',mapping]);register(program);register(mapping)
                mapped=json.loads(mapping.read_text());require(mapped['source']==source.name and mapped['mappings'],'empty/wrong source map');lines=program.read_text().splitlines()
                require(all(0<r['core_line']<=len(lines) and r['line']>0 and r['column']>0 for r in mapped['mappings']),'invalid actual Source map positions');report['source_maps'].append(dict(treatment=treatment,calls=calls,observed=mapped));save()
                require({row.get('source',mapped['source']) for row in mapped['mappings']}=={'application.vive','std/vector.vive'},'actual Source map must retain caller and defining vendor origins')
                run(label+'-Core',[tools['vive'],'check',program])
                actuals=[json.loads(line) for line in run(label+'-Reference',[args.lake,'env','lean','--run',reference,program,*[','.join(map(str,r['inputs']))+'/'+str(r['deny_allocation']) for r in rows]]).splitlines()]
                require(len(actuals)==len(rows),'Reference batch incomplete')
                for literal,actual in zip(rows,actuals):
                    report['reference'].append(dict(treatment=treatment,calls=calls,id=literal['id'],observed=actual));save();require(actual==literal['reference_expected'],'full independent Reference tuple differs')
                unit=directory/'unit.c';unit.write_text(run(label+'-native-export',[tools['nativeC'],'export',program,'surface_export','vive_vector']));register(unit)
                require(re.search(r'bool\s+vive_vector\s*\(\s*(?:uint64_t\s+\w+\s*,\s*){4}(?:uint64_t\s*\*\s*\w+\s*,\s*){3}uint64_t\s*\*\s*\w+\s*\)\s*\{',unit.read_text()),'actual native definition is not four inputs/four output pointers')
                host=directory/'observer.c';host.write_bytes(observer.read_bytes());register(host);require(host.read_bytes()==observer.read_bytes(),'original physical observer changed')
                for opt in ('0','2'):
                    binary=directory/('observe-O'+opt);owned.append(binary)
                    run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',core/'runtime',host,'-o',binary]);register(binary)
                    actuals=[json.loads(line) for line in run(label+'-native-O'+opt,[binary],stdin=stdin).splitlines()];require(len(actuals)==len(rows),'native batch incomplete')
                    for literal,actual in zip(rows,actuals):
                        report['native'].append(dict(treatment=treatment,calls=calls,opt=opt,id=literal['id'],observed=actual));save();require(actual==literal['expected'],'full native raw/value/request/free-callback/live tuple differs')
                sanitizers.append((treatment,calls,label,directory,host))
        require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(36,32,64,4,8),'ordinary lifetime matrix incomplete before sanitizer gate')
        report['ordinary_gate']=dict(status='passed',commands=36,Reference=32,native=64,maps=4,ELFs=8);save()
        for treatment,calls,label,directory,host in sanitizers:
            binary=directory/'observe-O1-asan-ubsan';owned.append(binary)
            run(label+'-cc-O1-asan-ubsan',[args.cc,'-std=c11','-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer','-fno-pie','-no-pie','-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',core/'runtime',host,'-o',binary]);register(binary)
            actuals=[json.loads(line) for line in run(label+'-native-O1-asan-ubsan',[binary],stdin=stdin).splitlines()];require(len(actuals)==len(rows),'sanitizer batch incomplete')
            for literal,actual in zip(rows,actuals):
                report['native'].append(dict(treatment=treatment,calls=calls,opt='1-asan-ubsan',id=literal['id'],observed=actual));save();require(actual==literal['expected'],'sanitizer full native tuple differs')
        guard();require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(44,32,96,4,12),'matrix incomplete')
        report.update(status='passed',counts=dict(commands=44,Reference=32,native=96,maps=4,ELFs=12,new_independent_histories=0,reused_input_histories=8,normal_native_refusal_observations=0));code=0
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
