"""Fourteen frozen std.order histories across Source and package delivery."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
from zipfile import ZipFile

sys.dont_write_bytecode=True

def require(test,message):
    if not test:raise ValueError(message)
def exact(a,b):return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def stamp(path):
    s=path.stat();return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('root','output','lake','cc'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):p.add_argument('--'+name,required=True)
    p.add_argument('--execute',action='store_true');a=p.parse_args();root=a.root.resolve();out=a.output.resolve()
    require(a.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required');out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,commands=[],signatures=[],apis=[],reference=[],native=[],headers=[],retired=[]);owned=[];code=1;started=time.monotonic()
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*args):return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',pin) for pin in (a.revision,a.tools_source,a.packet_revision)),'full pins required');require(a.packet_revision=='ca644b862dc76b92aaee16640097b0b632f4879d','original frozen std.order packet required');require(git('rev-parse','HEAD')==a.revision and git('rev-parse',a.tools_source)==a.tools_source,'source/tool pins differ')
        require(a.cc.is_absolute() and a.cc.is_file() and not a.cc.resolve().is_relative_to(root),'system CC required');require(a.lake.is_absolute() and a.lake.is_file(),'prebuilt Lake required')
        here=root/'surface/tests/stdlib/order';frozen=git('ls-tree','-r','--name-only',a.packet_revision,'--',str(here.relative_to(root))).splitlines();require(len(frozen)==3,'original three-file order packet required')
        for rel in frozen:require((root/rel).read_bytes()==subprocess.check_output(['git','show',a.packet_revision+':'+rel],cwd=root),'frozen packet differs: '+rel)
        packet=json.loads((here/'CASES.json').read_text());require(packet['schema']=='std-order-independent-cases-1','wrong packet');rows=[dict(row,source_entry=row['entry'],entry='order_client.'+row['entry'],package='client',symbol='vive_order_'+row['entry']) for row in packet['rows']];require(len(rows)==14,'fourteen frozen histories required')
        entries=list(dict.fromkeys(row['source_entry'] for row in rows));symbols=[next(row['symbol'] for row in rows if row['source_entry']==entry) for entry in entries];require(len(entries)==len(set(symbols))==8 and all(len(row['inputs'])==2 for row in rows),'eight two-input roots required')
        # Independent selected contracts follow only the frozen entry signatures.
        # Imported multi-module graphs qualify nominal names; Bool stays intrinsic.
        # Internal Delta/Secret implementation domains are not API roots.
        domains={'Count':[0,9],'Byte':[0,255],'Word':[0,'18446744073709551615']}
        parameter_domains={entry:('Byte' if entry=='run_less' else 'Word' if entry=='run_wide' else 'Count') for entry in entries}
        result_types={entry:('Count' if entry in ('run_min','run_max') else 'Word' if entry=='run_wide' else 'Bool') for entry in entries}
        selected={}
        for entry in entries:
            ty=parameter_domains[entry];names=['value','upper'] if entry=='run_within' else ['a','b']
            selected[entry]=dict(profile='scalar-0',module='order_client',domains={'order_client.'+ty:domains[ty]},functions={entry:dict(parameters=[[name,'order_client.'+ty] for name in names],result='Bool' if result_types[entry]=='Bool' else 'order_client.'+result_types[entry])})
        treatments={'order':{'source':'client.vive'}};api_literals={'order':selected}
        std=root/'surface/std/order.vive';client_bytes=(here/'client.vive').read_bytes();require(client_bytes.count(b'import std.order as o;')==1,'frozen std.order import differs')
        tools={n:root/'core/.lake/build/bin'/n for n in ('vive','surfaceCompiler','nativeC','packageCore')};tools.update(lake=a.lake,lean=a.lake.parent/'lean',cc=a.cc,python=Path(sys.executable).resolve())
        reference_host=root/'surface/tests/host-ordering/HostReference.lean';body=Path(__file__).resolve().with_name('batch-body.c');require(body.is_file(),'reviewed input-only batch observer required beside receiver')
        selected=[root/rel for rel in frozen]+[std,root/'vive',root/'surface/vive',reference_host,*sorted((root/'core/tools/packages').glob('*.py')),*sorted((root/'surface/tools').glob('*.py'))];blobs={}
        for path in selected:
            rel=str(path.relative_to(root));require(path.read_bytes()==subprocess.check_output(['git','show',a.revision+':'+rel],cwd=root),'tracked input differs: '+rel);blobs[rel]=git('rev-parse',a.revision+':'+rel)
        stats={str(path):stamp(path) for path in [*selected,*tools.values(),Path(__file__).resolve(),body]}
        tree=out/'owned';tree.mkdir();packages={};caches={}
        standalone=tree/'standalone';(standalone/'std').mkdir(parents=True);(standalone/'client.vive').write_bytes(client_bytes);(standalone/'std/order.vive').write_bytes(std.read_bytes())
        source_paths={'order':standalone/'client.vive'}
        for name in ('library','client'):
            directory=tree/name;directory.mkdir();packages[name]=directory;caches[name]=out/('cache-'+name)
        (packages['library']/'order.vive').write_bytes(std.read_bytes())
        (packages['library']/'vive.toml').write_text('[package]\nlanguage="1"\nname="order_library"\nversion="1"\n[[module]]\nname="std.order"\nsurface=["order.vive"]\n')
        (packages['client']/'source.vive').write_bytes(client_bytes.replace(b'import std.order as o;',b'import order_library.std.order as o;',1))
        (packages['client']/'vive.toml').write_text('[package]\nlanguage="1"\nname="order_client_package"\nversion="1"\n[dependencies]\norder_library={artifact="../order-library.vpkg"}\n[[module]]\nname="order_client"\nsurface=["source.vive"]\n[exports]\n'+''.join('"order_client.'+entry+'"="'+sym+'"\n' for entry,sym in zip(entries,symbols)))
        origin='order_library@1/std.order';archive=tree/'order-library.vpkg';archive_cache=out/'cache-archive-query'
        for path in tree.rglob('*'):
            if path.is_file() and path!=packages['library']/'order.vive':stats[str(path)]=stamp(path)
        native_tape=out/'native-inputs.txt';native_tape.write_text(''.join(f"{index} {entries.index(row['source_entry'])} {row['inputs'][0]} {row['inputs'][1]}\n" for index,row in enumerate(rows)));stats[str(native_tape)]=stamp(native_tape)
        (out/'scratch').mkdir();env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',VIVE_PACKAGE_CORE=str(tools['packageCore']),TMPDIR=str(out/'scratch'),PATH=os.environ.get('PATH','')+os.pathsep+str(a.lake.parent))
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
            report['commands'].append(item);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save();require(item['exit']==0 and not item.get('interrupted'),label+': unexpected actual child status');guard();return stdout
        def command(action,name,*extra):return [root/'vive','package',action,packages[name],'--cache',caches[name],'--cc',a.cc,*extra]
        def absent():require(not (packages['library']/'order.vive').exists(),'producer Source unexpectedly available')
        def native_expected(index,row):return dict(index=index,ok=row['outer'],words=row['words'],raw_words=row['words'] if row['outer'] else [987654321])
        def make_host(work,headers):
            texts=[header.read_text() for header in headers]
            for sym in symbols:require(any(re.search(r'bool\s+'+re.escape(sym)+r'\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*;',text) for text in texts),'actual emitted header does not declare two-word/pointer symbol: '+sym)
            marker='            /* Actual header-declared calls are inserted here. */';text=body.read_text();require(text.count(marker)==1,'batch observer insertion site differs');dispatch='\n'.join(f'            case {index}: ok={sym}(a,b,&out.value);break;' for index,sym in enumerate(symbols));observer=work/'observer.c';observer.write_text(''.join('#include '+json.dumps(str(header))+'\n' for header in headers)+text.replace(marker,dispatch));register(observer);report['headers'].append(dict(work=str(work),headers=[dict(path=str(header),sha256=sha(header),text=text) for header,text in zip(headers,texts)]));save();return observer
        def observe_native(label,binary,route,calls,opt):
            actuals=[json.loads(line) for line in run(label,[binary,native_tape]).splitlines()];require(len(actuals)==14,'native batch incomplete')
            for index,(row,actual) in enumerate(zip(rows,actuals)):
                require(exact(actual,native_expected(index,row)),'native false-value/raw refusal/fullword differs');report['native'].append(dict(route=route,calls=calls,opt=opt,id=row['id'],observed=actual));save()
        count=45;counts=dict(commands=count,Reference=42,native=84,manual_histories=14,native_hosts=6,shared_libraries=2,Source_calls=['inline','shared'],package_calls='fixed incumbent lowering')
        (out/'plan.json').write_text(json.dumps(dict(revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,input_blobs=blobs,counts=counts,packet=packet,observer_sha256=sha(body),limits=['Fourteen manual histories repeat across Source/package modes and optimization flags; false value0 is successful publication and differs from raw refusal.','Logical Bool already uses word carriers with Bool0..1 guards. std.order introduces no new physical Bool ABI. Delta-8..7 is internal; wide words preserve exact unsigned64 transport.','Native batch receives row index, entry selector and two raw inputs; it contains no expected results. Actual emitted headers are the declaration authority.','Package uses no --calls flag, no mutation study, no new instance key, no performance claim or broad/archive campaign.']),indent=2)+'\n');report['status']='prepared';save()
        if not a.execute:code=0
        else:
            report['status']='running';run('producer-check',command('check','library'));run('producer-pack',command('pack','library','--no-summaries','-o',archive))
            with ZipFile(archive) as z:
                names=z.namelist();image=json.loads(z.read('interface.json'));meta=json.loads(z.read('package.json'));require('optimization.json' not in names and not any(n.startswith('bodies/') for n in names) and image['members']==[] and meta['objects']=={},'zero-demand definitions depend on concrete demand/optional summary/body');logical=list(image['logical'].values());require(len(logical)==1 and {r['name'] for r in logical[0]['sourceSchemes']}=={'min','max','same','less','within'} and all(r['origin']==origin for r in logical[0]['sourceSchemes']),'required std.order definitions differ');report['required_definitions']=logical[0]['sourceSchemes']
            (packages['library']/'order.vive').unlink();absent()
            for name,parameters,result in [('min',[('a','T'),('b','T')],'T'),('max',[('a','T'),('b','T')],'T'),('same',[('a','T'),('b','T')],'Bool'),('less',[('a','T'),('b','T')],'Bool'),('within',[('value','T'),('low','T'),('high','T')],'Bool')]:
                actual=json.loads(run('archive-signature-'+name,[root/'vive','package','signature',archive,'--cache',archive_cache,'--entry','std.order.'+name]))['signatures'];require(len(actual)==1,'one selected archived signature required');sig=actual[0];require(sig['name']=='std.order.'+name and sig['type_params']==['T'] and sig['parameters']==[dict(name=n,type=t,mode='val') for n,t in parameters] and sig['success']==[dict(name='result',type=result)] and sig['failure']==[] and sig['scope']=='package' and sig['public'] is True,'actual archived std.order contract differs');report['signatures'].append(sig);save()
            run('client-check',command('check','client'))
            for row in rows:
                absent();actual=json.loads(run('package-Reference-'+row['id'],command('run',row['package'],'--entry',row['entry'],'--inputs',*row['inputs'])));require(exact(actual,dict(status='ok' if row['outer'] else 'err',result=row['words'][0] if row['outer'] else None)),'package Reference false-value/refusal differs');report['reference'].append(dict(route='package',id=row['id'],observed=actual));save()
            for opt in ('0','2'):
                work=out/('package-O'+opt);work.mkdir();libraries=[];headers=[]
                for name in ('client',):
                    absent();library=work/(name+'.so');header=work/(name+'.h');owned.append(library);run(name+'-build-O'+opt,command('build',name,'--profile','release','--cflag=-O'+opt,'--header',header,'-o',library));libraries.append(library);headers.append(header)
                observer=make_host(work,headers);binary=work/'observer';owned.append(binary);run('package-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types',observer,*libraries,'-o',binary]);observe_native('package-native-O'+opt,binary,'package',None,opt)
            for treatment,treatment_info in treatments.items():
                source=source_paths[treatment];checked=json.loads(run('standalone-Source',[root/'surface/vive','check',source]));require(checked['status']=='checked','vendored std.order client not admitted')
                for calls in ('inline','shared'):
                    label=treatment+'-'+calls;work=out/label;work.mkdir();group=work/'core';run(label+'-emit',[root/'surface/vive','emit-core-exports',source,*sum((['--entry',entry] for entry in entries),[]),'--calls',calls,'--bundle','--output-dir',group]);manifest=json.loads((group/'manifest.json').read_text());require([item['entry'] for item in manifest['entries']]==entries,'actual export group roots differ');core=group/manifest['core_module'];products={item['entry']:item for item in manifest['entries']}
                    for entry,item in products.items():require(exact({k:v for k,v in item['api'].items() if k!='fingerprint'},api_literals[treatment][entry]),'frozen selected API differs');report['apis'].append(dict(treatment=treatment,calls=calls,entry=entry,observed=item['api']))
                    run(label+'-Core',[tools['vive'],'check',core]);tape=work/'reference.json';tape.write_text(json.dumps([dict(id=row['id'],procedure=products[row['source_entry']]['core_entry'],inputs=[dict(kind='word',value=v) for v in row['inputs']]) for row in rows])+'\n');register(tape);actuals=json.loads(run(label+'-Reference',[a.lake,'env','lean','--run',reference_host,core,tape]));require(len(actuals)==14,'Source Reference batch incomplete')
                    for row,actual in zip(rows,actuals):require(actual['id']==row['id'] and exact({k:actual[k] for k in ('ok','words')},dict(ok=row['outer'],words=row['words'])),'Source Reference false-value/refusal differs');report['reference'].append(dict(route=treatment,calls=calls,id=row['id'],observed=actual));save()
                    native=work/'native';native.mkdir();run(label+'-nativeC',[tools['nativeC'],'export-many','--interface',native/'interface.json',core,native,*sum(([products[entry]['core_entry'],sym] for entry,sym in zip(entries,symbols)),[])]);headers=[native/(sym+'.abi.h') for sym in symbols];observer=make_host(work,headers)
                    for opt in ('0','2'):
                        binary=work/('observer-O'+opt);owned.append(binary);run(label+'-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-I',root/'core/runtime',observer,*[native/(sym+'.c') for sym in symbols],'-o',binary]);observe_native(label+'-native-O'+opt,binary,treatment,calls,opt)
            require(len(report['commands'])==count and Counter(item['exit'] for item in report['commands'])=={0:count},'actual command matrix incomplete');require((len(report['reference']),len(report['native']),len(owned))==(counts['Reference'],counts['native'],counts['native_hosts']+2),'actual observation matrix incomplete');guard();report.update(status='passed',counts=counts);code=0
    except (Exception,KeyboardInterrupt) as error:report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            try:
                for path in owned:
                    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(out),'owned native cleanup boundary');s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
                report['retired_absent']=all(not path.exists() for path in owned)
                for path in [*caches.values(),archive_cache]:
                    if path.exists():require(path.parent==out and not path.is_symlink(),'owned cache boundary');shutil.rmtree(path)
            except Exception as error:report.update(status='failed',cleanup_failure=str(error));code=1
        else:report['retained_outputs']=[str(path) for path in owned if path.exists()]
        report['seconds']=time.monotonic()-started;save();(out/'actual.exit').write_text(str(code)+'\n');(out/'summary.json').write_text(json.dumps(dict(status=report['status'],actual_exit=code,counts=report.get('counts'),retired_absent=report.get('retired_absent'),seconds=report['seconds']),indent=2)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}));return code

if __name__=='__main__':raise SystemExit(main())
