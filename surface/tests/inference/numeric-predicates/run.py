"""Historical replay for the source and tool revisions in QUALIFIED.md.

Run this frozen packet with its original checkout and compiler. It uses
--no-summaries and expects generic definitions without worker bodies.
For current source, run python3 -m unittest surface.tests.component.test_numeric_predicates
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
import tomllib
from zipfile import ZipFile

sys.dont_write_bytecode=True

def require(test,message):
    if not test:raise ValueError(message)
def exact(a,b):return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def stamp(path):
    s=path.stat();return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns]
def wire(contract):return dict(contract,fingerprint=hashlib.sha256(json.dumps(contract,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest())

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('root','output','lake','cc'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):p.add_argument('--'+name,required=True)
    p.add_argument('--execute',action='store_true');a=p.parse_args();root=a.root.resolve();out=a.output.resolve()
    require(a.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required');out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,commands=[],signatures=[],apis=[],reference=[],native=[],headers=[],instances=[],retired=[]);owned=[];code=1;started=time.monotonic()
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*args):return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',pin) for pin in (a.revision,a.tools_source,a.packet_revision)),'full pins required');require(a.packet_revision=='777e99ffa082c99f92c069a3d85804b47d6988fd','original frozen predicate packet required');require(git('rev-parse','HEAD')==a.revision and git('rev-parse',a.tools_source)==a.tools_source,'source/tool pins differ')
        require(a.cc.is_absolute() and a.cc.is_file() and not a.cc.resolve().is_relative_to(root),'system CC required');require(a.lake.is_absolute() and a.lake.is_file(),'prebuilt Lake required')
        here=root/'surface/tests/inference/numeric-predicates';frozen=git('ls-tree','-r','--name-only',a.packet_revision,'--',str(here.relative_to(root))).splitlines();require(len(frozen)==26,'original twenty-six-file predicate packet required')
        for rel in frozen:require((root/rel).read_bytes()==subprocess.check_output(['git','show',a.packet_revision+':'+rel],cwd=root),'frozen packet differs: '+rel)
        packet=json.loads((here/'EXPECTED.json').read_text());require(packet['schema']=='proposed-numeric-predicate-result-manual-packet-1','wrong packet');rows=packet['contexts'];require(len(rows)==8,'eight frozen histories required')
        entries=list(dict.fromkeys(row['source_entry'] for row in rows));symbols=[next(row['symbol'] for row in rows if row['source_entry']==entry) for entry in entries];require(len(entries)==len(set(symbols))==4 and all(len(row['inputs'])==2 for row in rows),'four two-input concrete roots required')
        treatments=packet['source_treatments'];api_literals=packet['selected_api_literals'];require(set(treatments)==set(api_literals),'all Source treatments require frozen selected API literals')
        tools={n:root/'core/.lake/build/bin'/n for n in ('vive','surfaceCompiler','nativeC','packageCore')};tools.update(lake=a.lake,lean=a.lake.parent/'lean',cc=a.cc,python=Path(sys.executable).resolve())
        reference_host=root/'surface/tests/host-ordering/HostReference.lean';body=Path(__file__).resolve().with_name('batch-body.c');require(body.is_file(),'reviewed input-only batch observer required beside receiver')
        selected=[root/rel for rel in frozen]+[root/'vive',root/'surface/vive',reference_host,*sorted((root/'core/tools/packages').glob('*.py')),*sorted((root/'surface/tools').glob('*.py'))];blobs={}
        for path in selected:
            rel=str(path.relative_to(root));require(path.read_bytes()==subprocess.check_output(['git','show',a.revision+':'+rel],cwd=root),'tracked input differs: '+rel);blobs[rel]=git('rev-parse',a.revision+':'+rel)
        stats={str(path):stamp(path) for path in [*selected,*tools.values(),Path(__file__).resolve(),body]}
        tree=out/'owned';tree.mkdir();packages={};caches={};manifests={}
        for name in ('library','client_count','client_byte'):
            directory=tree/name;directory.mkdir();packages[name]=directory;caches[name]=out/('cache-'+name)
            for filename in ('source.vive','vive.toml'):(directory/filename).write_bytes((here/name/filename).read_bytes())
            manifests[name]=tomllib.loads((directory/'vive.toml').read_text())
        for row in rows:require(manifests[row['package']]['exports'][row['entry']]==row['symbol'],'literal native symbol differs from frozen manifest')
        producer=manifests['library']['package'];origin=producer['name']+'@'+producer['version']+'/predicates';archive=tree/'predicate-library.vpkg';archive_cache=out/'cache-archive-query'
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
        def absent():require(not (packages['library']/'source.vive').exists(),'producer Source unexpectedly available')
        def native_expected(index,row):return dict(index=index,ok=row['outer'],words=row['words'],raw_words=row['words'] if row['outer'] else [987654321])
        def make_host(work,headers):
            texts=[header.read_text() for header in headers]
            for sym in symbols:require(any(re.search(r'bool\s+'+re.escape(sym)+r'\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*;',text) for text in texts),'actual emitted header does not declare two-word/pointer symbol: '+sym)
            marker='            /* Actual header-declared calls are inserted here. */';text=body.read_text();require(text.count(marker)==1,'batch observer insertion site differs');dispatch='\n'.join(f'            case {index}: ok={sym}(a,b,&out.value);break;' for index,sym in enumerate(symbols));observer=work/'observer.c';observer.write_text(''.join('#include '+json.dumps(str(header))+'\n' for header in headers)+text.replace(marker,dispatch));register(observer);report['headers'].append(dict(work=str(work),headers=[dict(path=str(header),sha256=sha(header),text=text) for header,text in zip(headers,texts)]));save();return observer
        def observe_native(label,binary,route,calls,opt):
            actuals=[json.loads(line) for line in run(label,[binary,native_tape]).splitlines()];require(len(actuals)==8,'native batch incomplete')
            for index,(row,actual) in enumerate(zip(rows,actuals)):
                require(exact(actual,native_expected(index,row)),'native false-value/raw refusal/fullword differs');report['native'].append(dict(route=route,calls=calls,opt=opt,id=row['id'],observed=actual));save()
        def instance_snapshot(name):
            with sqlite3.connect((caches[name]/'packages.sqlite').as_uri()+'?mode=ro',uri=True) as db:images=[json.loads(value) for (value,) in db.execute("SELECT value FROM artifacts WHERE kind='header'")]
            sigs=[member['signature'] for image in images for member in image['members'] if member['signature']['name'].startswith('mixed_instance_')];require(len(sigs)==len({s['name'] for s in sigs})=={'client_count':3,'client_byte':1}[name] and all(s['isPrivate'] and s['params']==[] for s in sigs),'predicate instance keys lost exact nominal/declaration identity');report['instances'].append(dict(package=name,signatures=sigs));save()
        count=25+18*len(treatments);counts=dict(commands=count,Reference=8+16*len(treatments),native=16+32*len(treatments),manual_histories=8,native_hosts=2+4*len(treatments),shared_libraries=4,Source_treatments=len(treatments),Source_calls=['inline','shared'],package_calls='fixed incumbent lowering')
        (out/'plan.json').write_text(json.dumps(dict(revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,input_blobs=blobs,counts=counts,packet=packet,observer_sha256=sha(body),limits=['Eight manual histories repeat across routes, call modes and optimization flags; false value0 is successful publication and differs from raw refusal.','Generic helpers return intrinsic Bool; public numeric Bit wrappers reuse existing package word/ProbeABI transport, not a new Bool-native ABI.','Native batch receives row index, entry selector and two raw inputs; it contains no expected results. Actual emitted headers are the declaration authority.','Package uses no --calls flag, no mutation study, no new instance key, no performance claim or broad/archive campaign.']),indent=2)+'\n');report['status']='prepared';save()
        if not a.execute:code=0
        else:
            report['status']='running';run('producer-check',command('check','library'));run('producer-pack',command('pack','library','--no-summaries','-o',archive))
            with ZipFile(archive) as z:
                names=z.namelist();image=json.loads(z.read('interface.json'));meta=json.loads(z.read('package.json'));require('optimization.json' not in names and not any(n.startswith('bodies/') for n in names) and image['members']==[] and meta['objects']=={},'zero-demand definitions depend on concrete demand/optional summary/body');logical=list(image['logical'].values());require(len(logical)==1 and {r['name'] for r in logical[0]['sourceSchemes']}=={'same','less','within'} and all(r['origin']==origin for r in logical[0]['sourceSchemes']),'required predicate definitions differ');report['required_definitions']=logical[0]['sourceSchemes']
            (packages['library']/'source.vive').unlink();absent()
            for name,parameters in [('same',[('a','T'),('b','T')]),('less',[('a','T'),('b','T')]),('within',[('value','T'),('low','T'),('high','T')])]:
                actual=json.loads(run('archive-signature-'+name,[root/'vive','package','signature',archive,'--cache',archive_cache,'--entry','predicates.'+name]))['signatures'];require(len(actual)==1,'one selected archived signature required');sig=actual[0];require(sig['name']=='predicates.'+name and sig['type_params']==['T'] and sig['parameters']==[dict(name=n,type=t,mode='val') for n,t in parameters] and sig['success']==[dict(name='result',type='Bool')] and sig['failure']==[] and sig['scope']=='package' and sig['public'] is True,'actual archived predicate contract differs');report['signatures'].append(sig);save()
            for name in ('client_count','client_byte'):run(name+'-cold',command('check',name));run(name+'-warm',command('check',name));instance_snapshot(name)
            for row in rows:
                absent();actual=json.loads(run('package-Reference-'+row['id'],command('run',row['package'],'--entry',row['entry'],'--inputs',*row['inputs'])));require(exact(actual,dict(status='ok' if row['outer'] else 'err',result=row['words'][0] if row['outer'] else None)),'package Reference false-value/refusal differs');report['reference'].append(dict(route='package',id=row['id'],observed=actual));save()
            for opt in ('0','2'):
                work=out/('package-O'+opt);work.mkdir();libraries=[];headers=[]
                for name in ('client_count','client_byte'):
                    absent();library=work/(name+'.so');header=work/(name+'.h');owned.append(library);run(name+'-build-O'+opt,command('build',name,'--profile','release','--cflag=-O'+opt,'--header',header,'-o',library));libraries.append(library);headers.append(header)
                observer=make_host(work,headers);binary=work/'observer';owned.append(binary);run('package-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types',observer,*libraries,'-o',binary]);observe_native('package-native-O'+opt,binary,'package',None,opt)
            for treatment,treatment_info in treatments.items():
                source=here/treatment_info['source'];checked=json.loads(run(treatment+'-Source',[root/'surface/vive','check',source]));require(checked['status']=='checked','Source treatment not admitted');sigs=json.loads(run(treatment+'-signatures',[root/'surface/vive','signature',source]));report['signatures'].append(dict(treatment=treatment,observed=sigs));save()
                by_name={item['name']:item for item in sigs['signatures']}
                if treatment!='monomorphic':
                    for helper,arity in [('same',2),('less',2),('within',3)]:
                        signature=by_name[helper];require(signature['type_params']==['T'] and [item['type'] for item in signature['parameters']]==['T']*arity and all(item['mode']=='val' for item in signature['parameters']) and signature['success']==[dict(name='result',type='Bool')] and signature['public']==(treatment=='public'),'Source exact generic predicate result/binder metadata differs')
                    relay=by_name['relay'];require(relay['public'] is False and [item['type'] for item in relay['parameters']]==['Byte','Byte'] and relay['success']==[dict(name='result',type='Bool')],'private relay did not infer Byte inputs/intrinsic Bool result')
                for calls in ('inline','shared'):
                    label=treatment+'-'+calls;work=out/label;work.mkdir();group=work/'core';run(label+'-emit',[root/'surface/vive','emit-core-exports',source,*sum((['--entry',entry] for entry in entries),[]),'--calls',calls,'--bundle','--output-dir',group]);manifest=json.loads((group/'manifest.json').read_text());require([item['entry'] for item in manifest['entries']]==entries,'actual export group roots differ');core=group/manifest['core_module'];products={item['entry']:item for item in manifest['entries']}
                    for entry,item in products.items():require(exact({k:v for k,v in item['api'].items() if k!='fingerprint'},api_literals[treatment][entry]),'frozen selected API differs');report['apis'].append(dict(treatment=treatment,calls=calls,entry=entry,observed=item['api']))
                    run(label+'-Core',[tools['vive'],'check',core]);tape=work/'reference.json';tape.write_text(json.dumps([dict(id=row['id'],procedure=products[row['source_entry']]['core_entry'],inputs=[dict(kind='word',value=v) for v in row['inputs']]) for row in rows])+'\n');register(tape);actuals=json.loads(run(label+'-Reference',[a.lake,'env','lean','--run',reference_host,core,tape]));require(len(actuals)==8,'Source Reference batch incomplete')
                    for row,actual in zip(rows,actuals):require(actual['id']==row['id'] and exact({k:actual[k] for k in ('ok','words')},dict(ok=row['outer'],words=row['words'])),'Source Reference false-value/refusal differs');report['reference'].append(dict(route=treatment,calls=calls,id=row['id'],observed=actual));save()
                    native=work/'native';native.mkdir();run(label+'-nativeC',[tools['nativeC'],'export-many','--interface',native/'interface.json',core,native,*sum(([products[entry]['core_entry'],sym] for entry,sym in zip(entries,symbols)),[])]);headers=[native/(sym+'.abi.h') for sym in symbols];observer=make_host(work,headers)
                    for opt in ('0','2'):
                        binary=work/('observer-O'+opt);owned.append(binary);run(label+'-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-I',root/'core/runtime',observer,*[native/(sym+'.c') for sym in symbols],'-o',binary]);observe_native(label+'-native-O'+opt,binary,treatment,calls,opt)
            require(len(report['commands'])==count and Counter(item['exit'] for item in report['commands'])=={0:count},'actual command matrix incomplete');require((len(report['reference']),len(report['native']),len(owned))==(counts['Reference'],counts['native'],counts['native_hosts']+4),'actual observation matrix incomplete');guard();report.update(status='passed',counts=counts);code=0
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
