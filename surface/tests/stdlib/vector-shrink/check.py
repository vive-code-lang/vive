"""Checked std.vector contraction replay with mandatory sanitizers; prepare only unless --execute."""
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
    args = parser.parse_args(); root = args.root.resolve(); core = root/'core'; here = root/'surface/tests/stdlib/vector-shrink'; out = args.output.resolve()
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
        require({str((here/n).relative_to(root)) for n in ('application.vive','CASES.json','README.md','observer.c','ORIGINS.json')}.issubset(names),'frozen five-file shrink packet required')
        for rel in names: require((root/rel).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=root),'frozen shrink packet changed: '+rel)
        library=root/'surface/std/vector.vive'; library_bytes=library.read_bytes()
        require(library_bytes==subprocess.check_output(['git','show',args.library_revision+':surface/std/vector.vive'],cwd=root),'production std.vector Git bytes differ')
        require(library_bytes==subprocess.check_output(['git','show',args.revision+':surface/std/vector.vive'],cwd=root),'production library differs from current pinned source')
        require(hashlib.sha256(library_bytes).hexdigest()=='22f45f3bab4c0c3c9e541bc1779c395f18b9832a5948f0f20c15f1a15954a1b5','original Source-validated std.vector declarations changed')
        data=json.loads((here/'CASES.json').read_text());rows=data['cases']
        require(data['schema']=='std-vector-shrink-cases-1' and len(rows)==len({r['id'] for r in rows})==8,'exact eight independent manual shrink cases required')
        require(data['provider']=='core/std/vector_transfer.vive' and data['reference']=='surface/tests/collections/vector/Reference.lean' and data['observer']=='observer.c' and data['native_symbol']=='vive_vector' and data['entry']=='run' and data['source']=='application.vive' and data['library']=='std/vector.vive' and data['intended_library']=='surface/std/vector.vive','unchanged provider/observer/module contract differs')
        origins=json.loads((here/'ORIGINS.json').read_text())
        require(origins['schema']=='std-vector-shrink-source-origins-1' and len(origins['references'])==7 and origins['no_compiler_change'] and origins['original_observer_immutable'],'exact source-rule origins required')
        for rel,original in origins['references'].items():
            require(identity(root/rel)['sha256']==original['sha256'] and git('rev-parse',args.revision+':'+rel)==original['git_blob'],'preserved Source/runtime/original observer changed: '+rel)
        for name,digest in origins['draft_files'].items():require(identity(here/name)['sha256']==digest,'frozen authored Source/observer/manual data changed: '+name)
        original_observer=root/'surface/tests/collections/vector/observer.c'
        require(identity(original_observer)['sha256']=='37812484fe7c16801434cda4c21a418d681e7b69f7b8b666e044ce50f2f5f526','original growth-only observer changed')
        api=dict(profile='scalar-0',module='vector_shrink_client',functions={'run':dict(parameters=[['count','vector_shrink_client.Count'],['capacity','vector_shrink_client.Capacity'],['mode','vector_shrink_client.Mode'],['guard','Bool']],result='vector_shrink_client.Report')},domains={'vector_shrink_client.Count':[0,3],'vector_shrink_client.Capacity':[0,5],'vector_shrink_client.Mode':[0,3],'vector_shrink_client.Code':[0,1099511627775]},sums={'vector_shrink_client.Report':[['Complete',['Bool','vector_shrink_client.Code','vector_shrink_client.Count']],['OpenRefused',[]],['BuildRefused',[]]]})
        # Interface.domainJson encodes integer bounds before apiFingerprint.
        wire_spec=importlib.util.spec_from_file_location('_std_vector_json_wire',root/'surface/tools/json_wire.py');wire=importlib.util.module_from_spec(wire_spec);wire_spec.loader.exec_module(wire)
        api=wire.encode(api)
        api['fingerprint']=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        tools={n:core/'.lake/build/bin'/n for n in ('vive','nativeC','surfaceCompiler','declarations')}; tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        tracked=git('ls-files','core','surface/compiler','surface/tools','surface/vive',str(here.relative_to(root)),str(Path(data['reference'])),str((here/data['observer']).relative_to(root))).splitlines()
        sources=[root/n for n in tracked if Path(n).suffix in ('.lean','.vive','.py','.h') or n in names or n.endswith(('lean-toolchain','surface/vive'))]
        require(not git('diff','--name-only',args.tools_source,'--','core/Vive','core/std','core/runtime'), 'current compiler/library differs from declared tool source')
        require(not git('diff','--name-only','HEAD','--',*[str(p.relative_to(root)) for p in sources]), 'selected tracked source is dirty')
        watched=list(dict.fromkeys([*sources,library,here/data['observer'],original_observer,*tools.values(),Path(__file__).resolve()])); stats={p:stamp(p) for p in watched}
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
        plan=dict(source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_identities=inputs,cases=data,api_literal=api,library_revision=args.library_revision,production_library=identity(library),source_rule_origins=origins,forecast=dict(commands=22,Reference=16,native=48,maps=2,ELFs=6),limits=['Eight new independent shrink histories repeat across two call modes and O0/O2/O1-ASan-UBSan. No compiler/profile change. Unsupported sanitizer compile/run is actual failure, never a skipped pass.','Unchanged Reference observes values/custody/attempts. The NEW allocator observes actual four raw words, requests, old/new/min-copy resize events AFTER operation completion, frees/live0. Original growth-only observer remains immutable. No Source capacity/ref API or finalizer-order claim.','Cooperative Source/tool pins are not a compiled-freshness or SDK attestation. No performance, size, token, native theorem or whole-agent claim.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n'); report.update(status='prepared',source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,plan=plan); save()
        if not args.execute: code=0; return code
        report['status']='running';save(); provider=root/data['provider']; reference=root/data['reference']; observer=here/data['observer']
        stdin=''.join(' '.join(map(str,r['inputs']+[r['deny_allocation']]))+'\n' for r in rows)
        options=['--entry','run','--core-library',provider,'--core-query','compiled','--lake',args.lake]
        for treatment,filename in [('stdlib','application.vive')]:
            source=out/filename;source.write_bytes((here/filename).read_bytes());register(source)
            vendor=out/'std'/'vector.vive';vendor.parent.mkdir();vendor.write_bytes(library_bytes);register(vendor)
            require(vendor.read_bytes()==library.read_bytes(),'vendored std.vector differs from production bytes')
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
                profiles=[('O0',['-O0']),('O2',['-O2']),('asan',['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'])]
                for profile,flags in profiles:
                    binary=directory/('observe-'+profile);owned.append(binary)
                    run(label+'-cc-'+profile,[args.cc,'-std=c11',*flags,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',core/'runtime',host,'-o',binary]);register(binary)
                    stdout=run(label+'-native-'+profile,[binary],stdin=stdin)
                    if profile=='asan':require(not report['commands'][-1]['stderr'],'sanitizer execution diagnostics; no skipped pass')
                    actuals=[json.loads(line) for line in stdout.splitlines()];require(len(actuals)==len(rows),'native batch incomplete')
                    for literal,actual in zip(rows,actuals):
                        report['native'].append(dict(treatment=treatment,calls=calls,profile=profile,id=literal['id'],observed=actual));save();require(actual==literal['expected'],'full actual raw-word/resize/request/free/live tuple differs')
        guard();require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(22,16,48,2,6),'matrix incomplete')
        report.update(status='passed',counts=dict(commands=22,Reference=16,native=48,maps=2,ELFs=6));code=0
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
