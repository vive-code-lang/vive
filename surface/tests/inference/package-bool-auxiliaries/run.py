"""Historical replay for the source and tool revisions in QUALIFIED.md.

Run this frozen packet with its original checkout and compiler. It uses
--no-summaries and expects generic definitions without worker bodies.
For current source, run python3 -m unittest surface.tests.component.test_package_bool_auxiliaries
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sqlite3
import subprocess
import sys
import time
from zipfile import ZipFile

PACKET='46a5325c0e696e0e8077ba134247d420abd4ab66'
sys.dont_write_bytecode=True

def require(test,message):
    if not test:raise ValueError(message)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def exact(a,b):return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)
def stamp(path):
    s=path.stat();return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('root','output','cc','lake'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source'):p.add_argument('--'+name,required=True)
    p.add_argument('--execute',action='store_true');p.add_argument('--source-controls',action='store_true');a=p.parse_args();root=a.root.resolve();out=a.output.resolve()
    require(a.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required');out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',revision=a.revision,tools_source_declared=a.tools_source,packet_revision=PACKET,commands=[],signatures=[],headers=[],instances=[],reference=[],native=[],retired=[]);owned=[];code=1;started=time.monotonic()
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*args):return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',pin) for pin in (a.revision,a.tools_source)),'full source/tool pins required');require(git('rev-parse','HEAD')==a.revision and git('rev-parse',a.tools_source)==a.tools_source,'source/tool pins differ')
        require(a.cc.is_absolute() and a.cc.is_file() and not a.cc.resolve().is_relative_to(root),'system CC required');require(a.lake.is_absolute() and a.lake.is_file(),'absolute prebuilt Lake required')
        here=root/'surface/tests/inference/package-bool-auxiliaries';frozen=git('ls-tree','-r','--name-only',PACKET,'--',str(here.relative_to(root))).splitlines();require(len(frozen)==16,'original sixteen-file packet required')
        for rel in frozen:require((root/rel).read_bytes()==subprocess.check_output(['git','show',PACKET+':'+rel],cwd=root),'frozen packet differs: '+rel)
        packet=json.loads((here/'EXPECTED.json').read_text());rows=packet['ordinary_contexts'];require(packet['schema']=='proposed-package-bool-auxiliary-manual-packet-1' and len(rows)==6,'exact six contexts required')
        host=root/'surface/tests/scalar-match-value/host.c';host_text=host.read_text();reference_host=root/'surface/tests/host-ordering/HostReference.lean'
        decl=r'#if VIVE_ARITHMETIC_ARITY == 1\nextern bool vive_arithmetic_run\(uint64_t,uint64_t \*\);\n#elif VIVE_ARITHMETIC_ARITY == 2\nextern bool vive_arithmetic_run\(uint64_t,uint64_t,uint64_t \*\);\n#else\n#error "arithmetic receiver requires one or two scalar inputs"\n#endif';require(len(re.findall(decl,host_text))==1,'canonical scalar host declaration block differs')
        tools={n:root/'core/.lake/build/bin'/n for n in ('packageCore','surfaceCompiler','nativeC','vive')};tools.update(cc=a.cc,lake=a.lake,lean=a.lake.parent/'lean',python=Path(sys.executable).resolve())
        selected=[root/rel for rel in frozen]+[host,reference_host,root/'vive',root/'surface/vive',*sorted((root/'core/tools/packages').glob('*.py'))];blobs={}
        for path in selected:
            rel=str(path.relative_to(root));require(path.read_bytes()==subprocess.check_output(['git','show',a.revision+':'+rel],cwd=root),'tracked input differs: '+rel);blobs[rel]=git('rev-parse',a.revision+':'+rel)
        stats={str(path):stamp(path) for path in [*selected,*tools.values(),Path(__file__).resolve()]}
        tree=out/'owned';tree.mkdir();packages={};caches={}
        for name in ('library','client_count','client_byte'):
            directory=tree/name;directory.mkdir();packages[name]=directory;caches[name]=out/('cache-'+name)
            for filename in ('source.vive','vive.toml'):(directory/filename).write_bytes((here/name/filename).read_bytes())
        archive=tree/'bool-scheme-library.vpkg';archive_cache=out/'cache-archive-query';(out/'scratch').mkdir()
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',VIVE_PACKAGE_CORE=str(tools['packageCore']),TMPDIR=str(out/'scratch'),PATH=os.environ.get('PATH','')+os.pathsep+str(a.lake.parent))
        def guard():
            require(git('rev-parse','HEAD')==a.revision and not git('status','--porcelain','--untracked-files=no','--','core','surface/tools','surface/vive','vive',*blobs),'HEAD/tracked source changed');require(all(stamp(Path(path))==value for path,value in stats.items()),'tool/input changed')
        def register(path):stats[str(path)]=stamp(path)
        def run(label,argv):
            guard();argv=list(map(str,argv));item=dict(label=label,argv=argv,expected_exit=0);start=time.monotonic()
            with subprocess.Popen(argv,cwd=root/'core',env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                try:stdout,stderr=child.communicate(timeout=240)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    try:os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    stdout,stderr=child.communicate();item['interrupted']=type(error).__name__
                item.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
            report['commands'].append(item);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save();require(item['exit']==0 and not item.get('interrupted'),label+': unexpected actual status');guard();return stdout
        def command(action,name,*extra):return [root/'vive','package',action,packages[name],'--cache',caches[name],'--cc',a.cc,*extra]
        def absent():require(not (packages['library']/'source.vive').exists(),'producer source unexpectedly available')
        def symbol(row):return 'vive_toggle_private' if row['entry'].endswith('run_private') else ('vive_toggle_count' if row['package']=='client_count' else 'vive_toggle_byte')
        def literal(row):return dict(ok=row['outer'],words=row['words'],raw_words=row['words'] if row['outer'] else [987654321])
        def header_matches(text,symbol):require(re.search(r'bool\s+'+re.escape(symbol)+r'\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*;',text),'actual emitted two-input/pointer header differs')
        def instance_snapshot(name,phase):
            absent();database=caches[name]/'packages.sqlite';require(database.is_file(),'actual persistent client cache missing')
            with sqlite3.connect(database.as_uri()+'?mode=ro',uri=True) as db:
                headers=[json.loads(value) for (value,) in db.execute("SELECT value FROM artifacts WHERE kind='header'")]
            instances=[member['signature'] for image in headers for member in image['members'] if member['signature']['name'].startswith('mixed_instance_')]
            names=[item['name'] for item in instances];require(len(names)==len(set(names))==({'client_count':2,'client_byte':1}[name]),'Bool values or equal-range nominals changed concrete instance identity')
            require(all(item['params']==[] and item['isPrivate'] for item in instances),'closed instances must remain private and monomorphic')
            report['instances'].append(dict(package=name,phase=phase,signatures=instances));save();return sorted(names)
        counts=dict(commands=35+(124 if a.source_controls else 0),package_Reference=6,package_native=12,source_Reference=24 if a.source_controls else 0,source_native=48 if a.source_controls else 0,native_hosts=6+(24 if a.source_controls else 0),shared_libraries=4,independent_histories=6)
        (out/'plan.json').write_text(json.dumps(dict(revision=a.revision,tools_source_declared=a.tools_source,packet_revision=PACKET,counts=counts,input_blobs=blobs,packet=packet,limits=['No package --calls flag: incumbent package lowering is fixed.','Six manual inputs are reused by package and optional Source controls; no extra independent history credit.','Flag is computed in Source: no third native Bool input or value-dependent instance key.','Native package builds use fixed release Core lowering and final -O0/-O2 C overrides; actual headers supply declarations.','No same-cache mutation, new ABI, benchmark, broad regression or archive campaign.']),indent=2)+'\n');report['status']='prepared';save()
        if not a.execute:code=0
        else:
            report['status']='running';run('producer-check',command('check','library'));run('producer-pack',command('pack','library','--no-summaries','-o',archive))
            with ZipFile(archive) as z:
                names=z.namelist();image=json.loads(z.read('interface.json'));metadata=json.loads(z.read('package.json'));require('optimization.json' not in names and not any(name.startswith('bodies/') for name in names) and metadata['objects']=={} and image['members']==[],'zero-demand definition depends on optional summary/body or concrete demand');logical=list(image['logical'].values());require(len(logical)==1,'one logical producer module required');schemes=logical[0]['sourceSchemes'];require(len(schemes)==1 and schemes[0]['name']=='extreme' and schemes[0]['origin']=='bool_scheme_library@1/extrema','required definition name/origin differs');report['required_definition']=schemes[0]
            (packages['library']/'source.vive').unlink();absent()
            signatures=json.loads(run('archive-signature',[root/'vive','package','signature',archive,'--cache',archive_cache,'--entry','extrema.extreme']))['signatures'];require(len(signatures)==1,'exact one archived signature required');sig=signatures[0]
            require(sig['name']=='extrema.extreme' and sig['scope']=='package' and sig['public'] is True and sig['kind']=='function' and sig['type_params']==['T'] and sig['parameters']==[dict(name='a',type='T',mode='val'),dict(name='b',type='T',mode='val'),dict(name='prefer_max',type='Bool',mode='val')] and sig['success']==[dict(name='result',type='T')] and sig['failure']==[] and sig.get('effects',[])==[],'archived [T,T,Bool] -> T signature differs');report['signatures'].append(sig);save()
            before={}
            for name in ('client_count','client_byte'):
                run(name+'-cold-check',command('check',name));run(name+'-warm-check',command('check',name));before[name]=instance_snapshot(name,'before-runtime')
            for row in rows:
                absent();actual=json.loads(run('package-Reference-'+row['id'],command('run',row['package'],'--entry',row['entry'],'--inputs',*row['inputs'])));want=dict(status='ok' if row['outer'] else 'err',result=row['words'][0] if row['outer'] else None);require(exact(actual,want),'manual package Reference status/result differs');report['reference'].append(dict(route='package',id=row['id'],observed=actual));save()
            for opt in ('0','2'):
                for name in ('client_count','client_byte'):
                    absent();work=out/(name+'-O'+opt);work.mkdir();library=work/'lib.so';header=work/'public.h';owned.append(library);run(name+'-build-O'+opt,command('build',name,'--profile','release','--cflag=-O'+opt,'--header',header,'-o',library));text=header.read_text();report['headers'].append(dict(package=name,opt=opt,text=text,sha256=sha(header)));save();group=[row for row in rows if row['package']==name]
                    for sym in dict.fromkeys(symbol(row) for row in group):
                        header_matches(text,sym);observer=work/(sym+'.c');observer.write_text(re.sub(decl,lambda _: '#include '+json.dumps(str(header)),host_text,count=1));binary=work/sym;owned.append(binary);run(sym+'-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-DVIVE_ARITHMETIC_ARITY=2','-Dvive_arithmetic_run='+sym,observer,library,'-o',binary])
                        for row in group:
                            if symbol(row)!=sym:continue
                            actual=json.loads(run('package-O'+opt+'-'+row['id'],[binary,*row['inputs']]));require(exact(actual,literal(row)),'full native word/raw sentinel differs');report['native'].append(dict(route='package',opt=opt,id=row['id'],observed=actual));save()
            for name in before:require(instance_snapshot(name,'after-runtime')==before[name],'runtime flag values created extra instance keys')
            if a.source_controls:
                entries=['run_count','run_byte','run_private']
                for treatment,filename in (('explicit','explicit.vive'),('source-scheme','source-scheme.vive')):
                    source=here/'controls'/filename;checked=json.loads(run(treatment+'-Source',[root/'surface/vive','check',source]));require(checked['status']=='checked','existing control Source not admitted');actual_sigs=json.loads(run(treatment+'-signatures',[root/'surface/vive','signature',source]));report['signatures'].append(dict(treatment=treatment,observed=actual_sigs));save()
                    for entry in entries:
                        group=[row for row in rows if row['source_entry']==entry]
                        for calls in ('inline','shared'):
                            label=treatment+'-'+entry+'-'+calls;work=out/label;work.mkdir();core=work/'program.vive';tape=work/'inputs.json';tape.write_text(json.dumps([dict(id=row['id'],procedure='surface_export',inputs=[dict(kind='word',value=value) for value in row['inputs']]) for row in group])+'\n');run(label+'-emit',[root/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',calls,'--output',core]);register(core);run(label+'-Core',[tools['vive'],'check',core]);actuals=json.loads(run(label+'-Reference',[a.lake,'env','lean','--run',reference_host,core,tape]));require(len(actuals)==len(group),'Source control Reference batch incomplete')
                            for row,actual in zip(group,actuals):
                                require(actual['id']==row['id'] and exact({k:actual[k] for k in ('ok','words')},dict(ok=row['outer'],words=row['words'])),'Source control Reference differs');report['reference'].append(dict(route=treatment,calls=calls,id=row['id'],observed=actual));save()
                            generated=work/'native.c';generated.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_arithmetic_run']));register(generated)
                            for opt in ('0','2'):
                                binary=work/('native-O'+opt);owned.append(binary);run(label+'-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-DVIVE_ARITHMETIC_ARITY=2','-I',root/'core/runtime',generated,host,'-o',binary])
                                for row in group:
                                    actual=json.loads(run(label+'-O'+opt+'-'+row['id'],[binary,*row['inputs']]));require(exact(actual,literal(row)),'Source control native differs');report['native'].append(dict(route=treatment,calls=calls,opt=opt,id=row['id'],observed=actual));save()
            require(len(report['commands'])==counts['commands'] and Counter(v['exit'] for v in report['commands'])=={0:counts['commands']},'focused status vector incomplete');require((len(report['reference']),len(report['native']),len(owned))==((30 if a.source_controls else 6),(60 if a.source_controls else 12),(34 if a.source_controls else 10)),'focused observation matrix incomplete');guard();report.update(status='passed',counts=counts);code=0
    except (Exception,KeyboardInterrupt) as error:report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            try:
                for path in owned:
                    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(out),'owned native cleanup boundary');s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
                report['retired_absent']=all(not path.exists() for path in owned)
                for path in [*caches.values(),archive_cache]:
                    if path.exists():require(path.parent==out and not path.is_symlink(),'owned cache cleanup boundary');shutil.rmtree(path)
            except Exception as error:report.update(status='failed',cleanup_failure=str(error));code=1
        else:report['retained_outputs']=[str(path) for path in owned if path.exists()]
        report['seconds']=time.monotonic()-started;save();(out/'actual.exit').write_text(str(code)+'\n');(out/'summary.json').write_text(json.dumps(dict(status=report['status'],actual_exit=code,counts=report.get('counts'),retired_absent=report.get('retired_absent'),seconds=report['seconds']),indent=2)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}));return code

if __name__=='__main__':raise SystemExit(main())
