"""Strict retained-pair Source forwarder replay; prepare only unless --execute."""
import argparse
import hashlib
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
    parser.add_argument('--fixture-root', type=Path)
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args(); root = args.root.resolve(); core = root/'core'; here = (args.fixture_root or root/'surface/tests/collections/retained-forwarders').resolve(); out = args.output.resolve()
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
        require(here.is_relative_to(root) and str((here/'CASE-REF.json').relative_to(root)) in names,'frozen actor packet reference required')
        for rel in names: require((root/rel).read_bytes() == subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=root), 'frozen actor packet changed: '+rel)
        ref=json.loads((here/'CASE-REF.json').read_text())
        require(ref['schema']=='retained-pair-forwarders-case-reference-1' and ref['revision']=='7ed9ce7065643f6a27dd127408e07dc60239b615' and ref['path']=='surface/tests/collections/retained-pair/CASES.json' and ref['case_count']==10 and ref['unchanged_manual_outputs'],'exact original ten-case reference required')
        casebytes=subprocess.check_output(['git','show',ref['revision']+':'+ref['path']],cwd=root)
        require(hashlib.sha256(casebytes).hexdigest()==ref['sha256'] and git('rev-parse',ref['revision']+':'+ref['path'])==ref['git_blob'],'frozen original case Git bytes differ')
        data=json.loads(casebytes); rows=data['cases']; treatments=ref['treatments']
        require(data['schema']=='two-retained-vector-append-cases-1' and len(rows)==len({r['id'] for r in rows})==10 and treatments==dict(control='control/entry.vive',wrapper='wrapper/entry.vive',alias='alias/entry.vive'),'three exact module treatments/ten original histories required')
        for rel in treatments.values():
            require(str((here/rel).relative_to(root)) in names and str((here/rel).with_name('bag.vive').relative_to(root)) in names,'frozen complete treatment modules required')
        require(str((here/'alias/bridge.vive').relative_to(root)) in names,'frozen existing bridge alias required')
        require(data['provider']=='core/std/vector_transfer.vive' and data['reference']=='surface/tests/collections/vector/Reference.lean' and data['observer']=='surface/tests/collections/vector/observer.c' and data['native_symbol']=='vive_vector' and data['entry']=='run','unchanged provider/observer/reference contract differs')
        frames=json.loads(subprocess.check_output(['git','show',ref['revision']+':surface/tests/collections/retained-pair/CHECKED-FRAMES.json'],cwd=root))
        for name,parameters in [('stdout.json',[dict(type='Vector<word>',name='vec',mode='edit'),dict(type='Vector<word>',name='donor',mode='edit')]),('reserve.json',[dict(type='Vector<word>',name='vec',mode='edit'),dict(type='word',name='additional',mode='read')])]:
            f=frames[name]['signatures'][0]; require(f['parameters']==parameters and f['public'] and f['kind']=='logical' and f['success']==f['failure']==[], 'checked append/reserve frame differs')
            expected=[p['name']+':'+p['type'] for p in parameters]; require(all(f['frame'][edge]==expected for edge in ('entry','ok','err')), 'checked both-exit retained inputs differ')
        api=dict(profile='scalar-0',module='retained_pair_forwarders',functions={'run':dict(parameters=[['n','retained_pair_forwarders.Count'],['m','retained_pair_forwarders.Count'],['spare','retained_pair_forwarders.Count'],['guard','Bool']],result='retained_pair_forwarders.Report')},domains={'retained_pair_forwarders.Count':[0,2],'retained_pair_forwarders.Code':[0,1099511627775]},sums={'retained_pair_forwarders.Report':[['Complete',['Bool','retained_pair_forwarders.Code','retained_pair_forwarders.Code']],['OpenRefused',[]],['BuildRefused',[]],['InvariantFailed',[]]]})
        api['fingerprint']=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        tools={n:core/'.lake/build/bin'/n for n in ('vive','nativeC','surfaceCompiler','declarations')}; tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        tracked=git('ls-files','core','surface/compiler','surface/tools','surface/vive',str(here.relative_to(root)),str(Path(data['reference'])),str(Path(data['observer']))).splitlines()
        sources=[root/n for n in tracked if Path(n).suffix in ('.lean','.vive','.py','.h') or n in names or n.endswith(('lean-toolchain','surface/vive'))]
        require(not git('diff','--name-only',args.tools_source,'--','core/Vive','core/std','core/runtime'), 'current compiler/library differs from declared tool source')
        require(not git('diff','--name-only','HEAD','--',*[str(p.relative_to(root)) for p in sources]), 'selected tracked source is dirty')
        watched=list(dict.fromkeys([*sources,root/data['observer'],*tools.values(),Path(__file__).resolve()])); stats={p:stamp(p) for p in watched}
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
        plan=dict(source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_identities=inputs,cases=data,case_reference=ref,treatments=treatments,api_literal=api,checked_frames=frames,forecast=dict(commands=54,Reference=60,native=120,maps=6,ELFs=12),limits=['The original ten independent histories repeat across three module treatments, two call modes and native optimization levels; no fresh semantic histories.','Reference records values/custody/attempt counts. Native allocator observes exact requests, forced relocation, frees/live0 and asserts untouched trap outputs. It does not print a raw sentinel array or prove address preservation/finalizer order.','Cooperative Source/tool pins are not a compiled-freshness or SDK attestation. No performance, size, token, native theorem or whole-agent claim.'])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n'); report.update(status='prepared',source_revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,plan=plan); save()
        if not args.execute: code=0; return code
        report['status']='running';save(); provider=root/data['provider']; reference=root/data['reference']; observer=root/data['observer']
        stdin=''.join(' '.join(map(str,r['inputs']+[r['deny_allocation']]))+'\n' for r in rows)
        options=['--entry','run','--core-library',provider,'--core-query','compiled','--lake',args.lake]
        for treatment,filename in treatments.items():
            source_folder=out/'sources'/treatment;source_folder.mkdir(parents=True);source=source_folder/'entry.vive'
            for original in (here/filename).parent.glob('*.vive'):
                copied=source_folder/original.name;copied.write_bytes(original.read_bytes());register(copied)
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
                        expected={k:v for k,v in literal['expected'].items() if k!='raw_words'}
                        report['native'].append(dict(treatment=treatment,calls=calls,opt=opt,id=literal['id'],observed=actual,trap_sentinels_asserted_by_unchanged_observer=literal['expected']['status']=='trap'));save();require(actual==expected,'full native value/request/free/live tuple differs')
        guard();require((len(report['commands']),len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(54,60,120,6,12),'matrix incomplete')
        report.update(status='passed',counts=dict(commands=54,Reference=60,native=120,maps=6,ELFs=12));code=0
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
