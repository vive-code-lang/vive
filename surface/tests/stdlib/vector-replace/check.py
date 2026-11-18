"""Std.vector replacement and caller scalar snapshots; prepare only unless --execute."""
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
    for name in ('revision', 'tools-source', 'packet-revision', 'library-revision'): parser.add_argument('--'+name, required=True)
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args(); root = args.root.resolve(); core = root/'core'; here = root/'surface/tests/stdlib/vector-replace'; out = args.output.resolve()
    require(args.output.is_absolute() and out != Path('/tmp') and out.is_relative_to('/tmp'), 'fresh absolute /tmp child required')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], apis={}, reference=[], native=[], source_maps=[], retired=[]); owned=[]; code=1
    def save():
        temp=out/'report.tmp'; temp.write_text(json.dumps(report, indent=2)+'\n'); temp.replace(out/'report.json')
    def git(*argv): return subprocess.check_output(['git', *argv], cwd=root, text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision,args.library_revision)), 'full Git pins required')
        require(git('rev-parse','HEAD') == args.revision and git('rev-parse',args.tools_source) == args.tools_source, 'source/tool pin differs')
        require(all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)), 'absolute Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(root), 'system CC must be outside repository outputs')
        names=git('ls-tree','-r','--name-only',args.packet_revision,'--',str(here.relative_to(root))).splitlines()
        required=['application.vive','std/vector.vive','CASES.json','INPUTS.json']
        require({str((here/n).relative_to(root)) for n in required}.issubset(names),'complete frozen search packet required')
        for rel in names:require((root/rel).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=root),'frozen input changed: '+rel)
        data=json.loads((here/'CASES.json').read_text());rows=data['cases']
        require(data['schema']=='std-vector-replace-cases-1' and len(rows)==len({r['id'] for r in rows})==8,'eight independent replacement histories required')
        require(data['source']=='application.vive' and data['library']=='std/vector.vive' and data['provider']=='core/std/vector_transfer.vive' and data['reference']=='surface/tests/collections/vector/Reference.lean' and data['observer']=='surface/tests/stdlib/vector-views/observer.c' and data['native_symbol']=='vive_vector' and data['entry']=='run','exact module/provider/observer contract differs')
        frozen=json.loads((here/'INPUTS.json').read_text());require(frozen['schema']=='std-vector-replace-source-inputs-1','frozen Source inputs required')
        for rel,digest in frozen['dependencies'].items():require(identity(root/rel)['sha256']==digest,'producer/runtime/observer/model changed: '+rel)
        for rel,digest in frozen['source_files'].items():require(identity(here/rel)['sha256']==digest,'frozen Source changed: '+rel)
        require(identity(here/'CASES.json')['sha256']==frozen['cases_sha256'],'independent manual data changed')
        original_observer=root/'surface/tests/stdlib/vector-views/observer.c'
        require(identity(original_observer)['sha256']=='c759dc88a7098866207a40c90a973becd7b38436f73dcc3ec6991eecd637712c','original free observer changed')
        production=root/'surface/std/vector.vive';require((here/'std/vector.vive').read_bytes()==production.read_bytes() and identity(production)['sha256']==frozen['production_module_sha256'],'vendored replacement module differs from production/pin')
        transition=frozen['allowed_Core_library_transition']; changed=transition['path']
        require(changed=='core/std/owned_vector.vive' and args.tools_source==frozen['compiler_tools_base']==transition['before_revision'],'explicit unchanged compiler tools base differs')
        before=subprocess.check_output(['git','show',args.tools_source+':'+changed],cwd=root)
        require(hashlib.sha256(before).hexdigest()==transition['before_sha256'],'Core library base differs')
        require(git('rev-parse',args.library_revision)==args.library_revision,'full library revision absent')
        library=subprocess.check_output(['git','show',args.library_revision+':'+changed],cwd=root)
        require((root/changed).read_bytes()==library and library!=before,'actual owned-vector helper must match separate approved library pin')
        require(git('diff','--name-only',args.tools_source,args.library_revision,'--','core/std').splitlines()==[changed],'only owned_vector library data may differ from unchanged tools base')
        require(not git('diff','--name-only',args.library_revision,'--','core/std'),'current library differs from separate library revision')
        api=dict(profile='scalar-0',module='vector_replace_client',functions={'run':dict(parameters=[['mode','vector_replace_client.Mode'],['index','std.vector.Count'],['item','std.vector.Value'],['original_item','std.vector.Value']],result='vector_replace_client.Report')},domains={'vector_replace_client.Mode':[0,7],'vector_replace_client.Code':[0,1099511627775],'std.vector.Count':[0,18446744073709551615],'std.vector.Value':[0,18446744073709551615]},sums={'vector_replace_client.Report':[['Replaced',['std.vector.Value','vector_replace_client.Code','std.vector.Value']],['Missing',['std.vector.Value','vector_replace_client.Code','std.vector.Value']],['OpenRefused',[]],['OperationRefused',[]],['Invalid',[]]]})
        wire_spec=importlib.util.spec_from_file_location('_vector_replace_wire',root/'surface/tools/json_wire.py');wire=importlib.util.module_from_spec(wire_spec);wire_spec.loader.exec_module(wire);api=wire.encode(api)
        api['fingerprint']=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        tools={n:core/'.lake/build/bin'/n for n in ('vive','nativeC','surfaceCompiler','declarations')}; tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        tracked=git('ls-files','core','surface/compiler','surface/tools','surface/vive',str(here.relative_to(root)),str(Path(data['reference'])),str(Path(data['observer']))).splitlines()
        sources=[root/n for n in tracked if Path(n).suffix in ('.lean','.vive','.py','.h') or n in names or n.endswith(('lean-toolchain','surface/vive'))]
        require(not git('diff','--name-only',args.tools_source,'--','core/Vive','core/runtime'), 'current compiler/library differs from declared tool source')
        require(not git('diff','--name-only','HEAD','--',*[str(p.relative_to(root)) for p in sources]), 'selected tracked source is dirty')
        watched=list(dict.fromkeys([*sources,production,original_observer,*[root/rel for rel in frozen['dependencies']],*tools.values(),Path(__file__).resolve()])); stats={p:stamp(p) for p in watched}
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
        plan=dict(source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,library_revision=args.library_revision,library_transition=dict(path=changed,before=dict(sha256=hashlib.sha256(before).hexdigest()),after=identity(root/changed)),input_identities=inputs,cases=data,api_literal=api,input_manifest=frozen,forecast=dict(commands=18,Reference=16,native=32,maps=2,ELFs=4),limits=['Eight independent replacement histories repeat across two call modes/O0O2. Actual fresh displaced words, order, ordinary Err and unchanged Source actuals use independent literals. Only separately pinned owned_vector Core library data changes; compiler tools and runtime are unchanged, not rebuilt.','Unchanged Reference and physical observer observe actual scalar values/custody/attempts and native raw/request/free/live tuples. No replacement history grows or contracts the vector; Err leaves all original words and Source scalar actuals reusable. Owning/generic element and trap paths are unqualified.','Cooperative Source/tool pins are not a compiled-freshness or SDK attestation. No performance, size, token, native theorem or whole-agent claim.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n'); report.update(status='prepared',source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,library_revision=args.library_revision,plan=plan); save()
        if not args.execute: code=0; return code
        report['status']='running';save(); provider=root/data['provider']; reference=root/data['reference']; observer=root/data['observer']
        stdin=''.join(' '.join(map(str,r['inputs']+[r['deny_allocation']]))+'\n' for r in rows)
        options=['--entry','run','--core-library',provider,'--core-query','compiled','--lake',args.lake]
        for treatment,filename in [('replace','application.vive')]:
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
        guard();require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(18,16,32,2,4),'matrix incomplete')
        report.update(status='passed',counts=dict(commands=18,Reference=16,native=32,maps=2,ELFs=4));code=0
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
