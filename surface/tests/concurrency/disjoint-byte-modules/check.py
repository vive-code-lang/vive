"""Imported byte workers and postawait parent reuse over explicitly reused contexts; prepare only unless --execute."""
import argparse
import errno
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
    args = parser.parse_args(); root = args.root.resolve(); core = root/'core'; here = root/'surface/tests/concurrency/disjoint-byte-modules'; out = args.output.resolve()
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
        required=['source.vive','worker.vive','CASES.json','REUSE.json']
        require({str((here/n).relative_to(root)) for n in required}.issubset(names),'complete frozen task packet required')
        for rel in names:require((root/rel).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=root),'frozen input changed: '+rel)
        data=json.loads((here/'CASES.json').read_text());rows=data['main_cases'];denials=data['native_only']
        require(data['schema']=='disjoint-byte-module-cases-1' and len(rows)==len({r['id'] for r in rows})==8 and len(denials)==1,'eight reused main histories plus one reused native-only launch refusal required')
        require(data['source']=='source.vive' and data['worker']=='worker.vive' and data['reference']=='surface/tests/libraries/byte-stores/Reference.lean' and data['entry']=='run' and data['native_symbol']=='vive_pointer','exact Source/model contract differs')
        require(data['actor_files']==['core/bench/concurrency/linux_launch_actor.c','core/bench/concurrency/linux_launch_actor.h','core/bench/concurrency/linux_thread_refusal.h'],'real launch actor contract differs')
        frozen=json.loads((here/'INPUTS.json').read_text());require(frozen['schema']=='disjoint-byte-module-source-inputs-1' and frozen['reuse_packet']=='2b9abe060a42ec48beae23c7a8805ca2325393fb','frozen Source inputs required')
        for rel,digest in frozen['dependencies'].items():require(identity(root/rel)['sha256']==digest,'Reference/real thread observer changed: '+rel)
        for rel,digest in frozen['source_files'].items():require(identity(here/rel)['sha256']==digest,'frozen actor/manual data changed: '+rel)
        observer=here/'host.c';require(identity(observer)['sha256']==frozen['host_sha256'],'input-only host changed')
        for rel in ['INPUTS.json','host.c']:
            require((here/rel).read_bytes()==subprocess.check_output(['git','show',args.revision+':'+str((here/rel).relative_to(root))],cwd=root),'receiver observer/manifest must be committed before execution')
        oldbytes=subprocess.check_output(['git','show',frozen['reuse_packet']+':'+frozen['old_case_path']],cwd=root)
        require(hashlib.sha256(oldbytes).hexdigest()==frozen['old_case_sha256'],'original frozen context packet differs')
        require((root/frozen['old_case_path']).read_bytes()==oldbytes,'original maintained packet changed')
        require(observer.read_bytes()==(root/'surface/tests/concurrency/disjoint-byte-workers/host.c').read_bytes(),'original native host must remain byte-identical')
        reuse=json.loads((here/'REUSE.json').read_text());require((reuse['reused_main_contexts'],reuse['reused_native_only_denials'],reuse['new_independent_contexts'])==(8,1,0),'reuse classification changed')
        old=json.loads(oldbytes);require(data['native_only']==old['native_only'],'original native denial changed')
        for current,previous in zip(rows,old['main_cases']):
            require(current['id']==previous['id'] and current['bytes']==previous['bytes'] and current['inputs']==previous['inputs'],'reused history inputs changed')
            for key in ('native_ok','words','raw_words','child','canaries_unchanged'):require(current['expected'][key]==previous['expected'][key],'original native oracle field changed: '+key)
        api=dict(profile='scalar-0-mutable-bytes',module='disjoint_byte_modules',functions={'run':dict(parameters=[['input','Bytes'],['split','disjoint_byte_modules.Index'],['a','worker.Value'],['b','worker.Value'],['front','worker.Mode'],['back','worker.Mode']],result={'Result':['disjoint_byte_modules.Total','disjoint_byte_modules.Launch']},effects=['spawn'],access={'input':'edit'})},domains={'disjoint_byte_modules.Index':[0,18446744073709551615],'worker.Value':[0,511],'worker.Mode':[0,2],'disjoint_byte_modules.Total':[0,65535],'disjoint_byte_modules.Launch':[0,0]})
        wire_spec=importlib.util.spec_from_file_location('_disjoint_module_wire',root/'surface/tools/json_wire.py');wire=importlib.util.module_from_spec(wire_spec);wire_spec.loader.exec_module(wire);api=wire.encode(api)
        api['fingerprint']=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        tools={n:core/'.lake/build/bin'/n for n in ('vive','nativeC','surfaceCompiler','declarations')}; tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        tracked=git('ls-files','core','surface/compiler','surface/tools','surface/vive',str(here.relative_to(root)),str(Path(data['reference'])),str((here/'host.c').relative_to(root))).splitlines()
        sources=[root/n for n in tracked if Path(n).suffix in ('.lean','.vive','.py','.h') or n in names or n.endswith(('lean-toolchain','surface/vive'))]
        require(not git('diff','--name-only',args.tools_source,'--','core/Vive','core/runtime'), 'current compiler/library differs from declared tool source')
        require(not git('diff','--name-only','HEAD','--',*[str(p.relative_to(root)) for p in sources]), 'selected tracked source is dirty')
        watched=list(dict.fromkeys([*sources,observer,here/'INPUTS.json',*[root/rel for rel in frozen['dependencies']],*tools.values(),Path(__file__).resolve()])); stats={p:stamp(p) for p in watched}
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
        plan=dict(source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_identities=inputs,cases=data,api_literal=api,input_manifest=frozen,forecast=dict(commands=50,Reference=16,native=36,maps=2,ELFs=4),limits=['Eight REUSED byte-effect histories plus one REUSED native-only launch refusal exercise imported Source workers and postawait parent read/store. ZERO new independent histories. Scalar/raw/canary/thread literals stay unchanged; only two explicitly frozen reached-tail byte arrays change. Rawtraps/no-start never reach the new tail.','Existing byte-stores Reference observes complete mutable frames and actual counters. Existing Linux launch actor runs one public call per process, verifies child settlement before API completion; no arbitrary interleaving/foreground event order or general race-freedom theorem is inferred.','Cooperative Source/tool pins are not a compiled-freshness or SDK attestation. No performance, size, token, native theorem or whole-agent claim.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n'); report.update(status='prepared',source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,plan=plan); save()
        if not args.execute: code=0; return code
        report['status']='running';save(); reference=root/data['reference']; actor=root/'core/bench/concurrency'
        require(sys.platform.startswith('linux'),'real Linux thread refusal actor required')
        options=['--entry','run']
        for treatment,filename in [('candidate','source.vive')]:
            folder=out/'sources'/treatment;folder.mkdir(parents=True);source=folder/'source.vive'
            for name in ('source.vive','worker.vive'):
                copied=folder/name;copied.write_bytes((here/name).read_bytes());register(copied)
            checked=json.loads(run(treatment+'-Source',[root/'surface/vive','check',source]));require(checked['status']=='checked','Source did not admit')
            actual=json.loads(run(treatment+'-API',[root/'surface/vive','api',source,*options]));report['apis'][treatment]=actual;save();require(actual==api,'entire Source-rule selected API differs')
            for calls in ('inline','shared'):
                label=treatment+'-'+calls;directory=out/label;directory.mkdir();program=directory/'program.vive';mapping=directory/'program.map.json'
                run(label+'-emit',[root/'surface/vive','emit-core-export',source,*options,'--calls',calls,'--output',program,'--map',mapping]);register(program);register(mapping)
                mapped=json.loads(mapping.read_text());require(mapped['source']==source.name and mapped['mappings'],'empty/wrong source map');lines=program.read_text().splitlines()
                require(all(0<r['core_line']<=len(lines) and r['line']>0 and r['column']>0 for r in mapped['mappings']),'invalid actual Source map positions');report['source_maps'].append(dict(treatment=treatment,calls=calls,observed=mapped));save()
                require({row.get('source',mapped['source']) for row in mapped['mappings']}=={'source.vive','worker.vive'},'actual map must preserve both imported worker and parent Source origins')
                for filename,anchor in frozen['map_anchors'].items():require(any(row.get('source',mapped['source'])==filename and row['line']==anchor for row in mapped['mappings']),'frozen worker-store or postawait parent-store map anchor missing: '+filename)
                run(label+'-Core',[tools['vive'],'check',program])
                tape=directory/'inputs.json';tape.write_text(json.dumps([dict(id=r['id'],bytes=r['bytes'],inputs=r['inputs'],mutable=True) for r in rows])+'\n');register(tape)
                actuals=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reference,program,'surface_export',tape]));require(len(actuals)==len(rows),'Reference batch incomplete')
                for literal,actual in zip(rows,actuals):
                    report['reference'].append(dict(treatment=treatment,calls=calls,id=literal['id'],observed=actual));save();require(actual==literal['reference_expected'],'full independent Reference tuple differs')
                unit=directory/'unit.c';unit.write_text(run(label+'-native-export',[tools['nativeC'],'export',program,'surface_export',data['native_symbol']]));register(unit)
                require(re.search(r'bool\s+vive_pointer\s*\(\s*uint8_t\s*\*\s*\w+\s*,\s*size_t\s+\w+\s*,\s*(?:uint64_t\s+\w+\s*,\s*){5}uint64_t\s*\*\s*\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',unit.read_text()),'actual native definition differs from confirmed mutableBytes plus five words/two outputs ABI')
                host=directory/'host.c';host.write_bytes(observer.read_bytes());register(host);require(host.read_bytes()==observer.read_bytes(),'input-only host changed')
                for opt in ('0','2'):
                    binary=directory/('observe-O'+opt);owned.append(binary)
                    run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-pthread','-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-Wl,--export-dynamic','-I',core/'runtime','-I',actor,actor/'linux_launch_actor.c',host,'-ldl','-o',binary]);register(binary)
                    for literal,policy in [(r,'admit') for r in rows]+[(r,'refuse') for r in denials]:
                        actual=json.loads(run(label+'-native-O'+opt+'-'+literal['id'],[binary,policy,','.join(map(str,literal['bytes'])) or '-',*literal['inputs']]))
                        report['native'].append(dict(treatment=treatment,calls=calls,opt=opt,id=literal['id'],policy=policy,observed=actual));save()
                        expected=json.loads(json.dumps(literal['expected']))
                        if expected['child']['create_status']=='EAGAIN':expected['child']['create_status']=errno.EAGAIN
                        require(actual==expected,'full native literal bytes/publication/canaries/child settlement tuple differs: '+literal['id'])
        guard();require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(50,16,36,2,4),'matrix incomplete')
        require(sum(r['policy']=='refuse' for r in report['native'])==4,'native-only launch refusal matrix incomplete')
        report.update(status='passed',counts=dict(commands=50,Reference=16,native=36,maps=2,ELFs=4,native_launch_refusals=4,reused_main_contexts=8,new_independent_contexts=0));code=0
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
