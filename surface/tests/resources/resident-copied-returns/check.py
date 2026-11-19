"""Copied resident returns: eight reused search cases plus three independent return-guard cases; prepare only unless --execute."""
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
    args = parser.parse_args(); root = args.root.resolve(); core = root/'core'; here = root/'surface/tests/resources/resident-copied-returns'; out = args.output.resolve()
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
        required=[t+'/'+p for t in ('control','candidate') for p in ('application.vive','std/vector.vive')]+['guard/'+t+'/'+p for t in ('control','candidate') for p in ('application.vive','std/vector.vive')]+['CASES.json','REUSE.json','guard/CASES.json','INPUTS.json']
        require({str((here/n).relative_to(root)) for n in required}.issubset(names),'complete frozen main/guard packet required')
        for rel in names:require((root/rel).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=root),'frozen input changed: '+rel)
        data=json.loads((here/'CASES.json').read_text());guard_data=json.loads((here/'guard/CASES.json').read_text())
        require(data['schema']=='resident-copied-return-cases-1' and len(data['cases'])==8 and guard_data['schema']=='resident-return-guard-cases-1' and len(guard_data['cases'])==3,'eight reused primary and three new guard contexts required')
        for group in (data,guard_data):
            require(group['treatments']==dict(control='control/application.vive',candidate='candidate/application.vive') and group['provider']=='core/std/vector_transfer.vive' and group['reference']=='surface/tests/collections/vector/Reference.lean' and group['observer']=='surface/tests/stdlib/vector-views/observer.c' and group['native_symbol']=='vive_vector' and group['entry']=='run','exact group producer/model/observer contract differs')
        require([r['inputs'] for r in guard_data['cases']]==[[1,7,1,9],[1,8,0,9],[1,8,1,9]],'frozen 7/8 boundary guard inputs changed')
        frozen=json.loads((here/'INPUTS.json').read_text());require(frozen['schema']=='resident-copied-return-source-inputs-1','frozen source manifest required')
        for rel,digest in frozen['source_files'].items():require(identity(here/rel)['sha256']==digest,'frozen Source/manual data changed: '+rel)
        for rel,digest in frozen['dependencies'].items():require(identity(root/rel)['sha256']==digest,'producer/model/physical observer changed: '+rel)
        original_observer=root/'surface/tests/stdlib/vector-views/observer.c'
        require(identity(original_observer)['sha256']=='c759dc88a7098866207a40c90a973becd7b38436f73dcc3ec6991eecd637712c','original c759 observer changed')
        oldbytes=subprocess.check_output(['git','show',frozen['reuse_packet']+':'+frozen['old_case_path']],cwd=root)
        require(hashlib.sha256(oldbytes).hexdigest()==frozen['old_case_sha256'] and (root/frozen['old_case_path']).read_bytes()==oldbytes,'original frozen find case packet changed')
        require(data['cases']==json.loads(oldbytes)['cases'],'all eight original case objects must remain exact')
        reuse=json.loads((here/'REUSE.json').read_text());require((reuse['reused_histories'],reuse['new_independent_histories'])==(8,0),'primary reuse classification changed')
        primary_api=dict(profile='scalar-0',module='vector_find_client',functions={'run':dict(parameters=[['mode','vector_find_client.Mode'],['key','vector_find_client.Word'],['first','vector_find_client.Word'],['second','vector_find_client.Word']],result='vector_find_client.Report')},domains={'vector_find_client.Mode':[0,7],'vector_find_client.Word':[0,18446744073709551615],'std.vector.Count':[0,18446744073709551615],'std.vector.Value':[0,18446744073709551615]},sums={'vector_find_client.Report':[['Hit',['std.vector.Count','std.vector.Count','std.vector.Value']],['Absent',['std.vector.Count','std.vector.Value']],['ReadFailed',[]],['OpenRefused',[]],['OperationRefused',[]],['Invalid',[]]]})
        guard_api=dict(profile='scalar-0',module='resident_return_guard_client',functions={'run':dict(parameters=[['cap','std.vector.Count'],['item','std.vector.Value'],['selected','Bool'],['replacement','std.vector.Value']],result='resident_return_guard_client.Report')},domains={'std.vector.Count':[0,18446744073709551615],'std.vector.Value':[0,18446744073709551615],'resident_return_guard_client.Code':[0,1099511627775]},sums={'resident_return_guard_client.Report':[['Returned',['std.vector.Value','std.vector.Value','resident_return_guard_client.Code']],['Refused',[]],['Invalid',[]]]})
        wire_spec=importlib.util.spec_from_file_location('_resident_copied_return_wire',root/'surface/tools/json_wire.py');wire=importlib.util.module_from_spec(wire_spec);wire_spec.loader.exec_module(wire)
        apis={}
        for name,literal in [('primary',primary_api),('guard',guard_api)]:
            api=wire.encode(literal);api['fingerprint']=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest();apis[name]=api
        tools={n:core/'.lake/build/bin'/n for n in ('vive','nativeC','surfaceCompiler','declarations')}; tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        tracked=git('ls-files','core','surface/compiler','surface/tools','surface/vive',str(here.relative_to(root)),str(Path(data['reference'])),str(data['observer'])).splitlines()
        sources=[root/n for n in tracked if Path(n).suffix in ('.lean','.vive','.py','.h') or n in names or n.endswith(('lean-toolchain','surface/vive'))]
        require(not git('diff','--name-only',args.tools_source,'--','core/Vive','core/std','core/runtime'), 'current compiler/library differs from declared tool source')
        require(not git('diff','--name-only','HEAD','--',*[str(p.relative_to(root)) for p in sources]), 'selected tracked source is dirty')
        watched=list(dict.fromkeys([*sources,root/data['observer'],original_observer,*tools.values(),Path(__file__).resolve()])); stats={p:stamp(p) for p in watched}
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
        plan=dict(source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_identities=inputs,cases=data,api_literals=apis,input_manifest=frozen,guard_cases=guard_data,forecast=dict(commands=88,Reference=44,native=132,maps=8,ELFs=24,primary_reused_histories=8,guard_new_histories=3),limits=['Primary eight original find histories are REUSED exactly; separate three NEW boundary7/8 cases exercise a selected return expression guard, an unselected invalid value and a selected trap. No owner/edit/pending/borrowed return is supplied. All ordinary cells for both cohorts complete before any ASan+UBSan cell.','Existing Reference and unchanged c759 observe actual scalar values/custody/attempts and complete native raw/request/free/live tuples. Physical frees alone are not a general loan theorem; admitted Core and explicit Source negatives establish modeled parent/loan/adapter restrictions separately.','Cooperative Source/tool pins are not a compiled-freshness or SDK attestation. No performance, size, token, native theorem or whole-agent claim.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n'); report.update(status='prepared',source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,plan=plan); save()
        if not args.execute: code=0; return code
        report['status']='running';save(); provider=root/data['provider']; reference=root/data['reference']; observer=root/data['observer']
        options=['--entry','run','--core-library',provider,'--core-query','compiled','--lake',args.lake]
        sanitizers=[]
        for cohort,cohort_root,cohort_data in [('primary',here,data),('guard',here/'guard',guard_data)]:
            rows=cohort_data['cases'];api=apis[cohort]
            stdin=''.join(' '.join(map(str,r['inputs']+[r['deny_allocation']]))+'\n' for r in rows)
            for variant,filename in cohort_data['treatments'].items():
                treatment=cohort+'-'+variant
                folder=out/'sources'/treatment;(folder/'std').mkdir(parents=True);source=folder/'application.vive'
                for name in ('application.vive','std/vector.vive'):
                    copied=folder/name;copied.write_bytes(((cohort_root/filename).parent/name).read_bytes());register(copied)
                checked=json.loads(run(treatment+'-Source',[root/'surface/vive','check',source,*options[2:]]));require(checked['status']=='checked','Source did not admit')
                actual=json.loads(run(treatment+'-API',[root/'surface/vive','api',source,*options]));report['apis'][treatment]=actual;save();require(actual==api,'entire Source-rule selected API differs')
                for calls in ('inline','shared'):
                    label=treatment+'-'+calls;directory=out/label;directory.mkdir();program=directory/'program.vive';mapping=directory/'program.map.json'
                    run(label+'-emit',[root/'surface/vive','emit-core-export',source,*options,'--calls',calls,'--output',program,'--map',mapping]);register(program);register(mapping)
                    mapped=json.loads(mapping.read_text());require(mapped['source']==source.name and mapped['mappings'],'empty/wrong source map');lines=program.read_text().splitlines()
                    require(all(0<r['core_line']<=len(lines) and r['line']>0 and r['column']>0 for r in mapped['mappings']),'invalid actual Source map positions');report['source_maps'].append(dict(cohort=cohort,treatment=treatment,calls=calls,observed=mapped));save()
                    require({row.get('source',mapped['source']) for row in mapped['mappings']}=={'application.vive','std/vector.vive'},'actual Source map must retain caller and defining vendor origins')
                    run(label+'-Core',[tools['vive'],'check',program])
                    actuals=[json.loads(line) for line in run(label+'-Reference',[args.lake,'env','lean','--run',reference,program,*[','.join(map(str,r['inputs']))+'/'+str(r['deny_allocation']) for r in rows]]).splitlines()]
                    require(len(actuals)==len(rows),'Reference batch incomplete')
                    for literal,actual in zip(rows,actuals):
                        report['reference'].append(dict(cohort=cohort,treatment=treatment,calls=calls,id=literal['id'],observed=actual));save();require(actual==literal['reference_expected'],'full independent Reference tuple differs')
                    unit=directory/'unit.c';unit.write_text(run(label+'-native-export',[tools['nativeC'],'export',program,'surface_export','vive_vector']));register(unit)
                    require(re.search(r'bool\s+vive_vector\s*\(\s*(?:uint64_t\s+\w+\s*,\s*){4}(?:uint64_t\s*\*\s*\w+\s*,\s*){3}uint64_t\s*\*\s*\w+\s*\)\s*\{',unit.read_text()),'actual native definition is not four inputs/four output pointers')
                    host=directory/'observer.c';host.write_bytes(observer.read_bytes());register(host);require(host.read_bytes()==observer.read_bytes(),'original physical observer changed')
                    for opt in ('0','2'):
                        binary=directory/('observe-O'+opt);owned.append(binary)
                        run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',core/'runtime',host,'-o',binary]);register(binary)
                        actuals=[json.loads(line) for line in run(label+'-native-O'+opt,[binary],stdin=stdin).splitlines()];require(len(actuals)==len(rows),'native batch incomplete')
                        for literal,actual in zip(rows,actuals):
                            report['native'].append(dict(cohort=cohort,treatment=treatment,calls=calls,opt=opt,id=literal['id'],observed=actual));save();require(actual==literal['expected'],'full native raw/value/request/free-callback/live tuple differs')
                    sanitizers.append((cohort,treatment,calls,label,directory,host,rows,stdin))
        require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(72,44,88,8,16),'ordinary lifetime matrix incomplete before sanitizer gate')
        report['ordinary_gate']=dict(status='passed',commands=72,Reference=44,native=88,maps=8,ELFs=16);save()
        for cohort,treatment,calls,label,directory,host,rows,stdin in sanitizers:
            binary=directory/'observe-O1-asan-ubsan';owned.append(binary)
            run(label+'-cc-O1-asan-ubsan',[args.cc,'-std=c11','-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer','-fno-pie','-no-pie','-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',core/'runtime',host,'-o',binary]);register(binary)
            actuals=[json.loads(line) for line in run(label+'-native-O1-asan-ubsan',[binary],stdin=stdin).splitlines()];require(len(actuals)==len(rows),'sanitizer batch incomplete')
            for literal,actual in zip(rows,actuals):
                report['native'].append(dict(cohort=cohort,treatment=treatment,calls=calls,opt='1-asan-ubsan',id=literal['id'],observed=actual));save();require(actual==literal['expected'],'sanitizer full native tuple differs')
        guard();require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(88,44,132,8,24),'matrix incomplete')
        require(sum(r['cohort']=='primary' for r in report['reference'])==32 and sum(r['cohort']=='guard' for r in report['reference'])==12 and sum(r['cohort']=='primary' for r in report['native'])==96 and sum(r['cohort']=='guard' for r in report['native'])==36,'cohort accounting incomplete')
        report.update(status='passed',counts=dict(commands=88,Reference=44,native=132,maps=8,ELFs=24,new_independent_histories=3,reused_input_histories=8,primary_Reference=32,guard_Reference=12,primary_native=96,guard_native=36));code=0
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
