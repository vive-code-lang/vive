"""Historical replay for the source and tool revisions in QUALIFIED.md.

Run this frozen packet with its original checkout and compiler. It uses
--no-summaries and expects generic definitions without worker bodies.
For current source, run python3 -m unittest surface.tests.component.test_package_numeric_schemes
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
import subprocess
import sys
import time
from zipfile import ZipFile

sys.dont_write_bytecode=True

def require(test,message):
    if not test: raise ValueError(message)

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def exact(a,b): return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)
def stamp(path):
    s=path.stat();return (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('root','output','cc'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):p.add_argument('--'+name,required=True)
    p.add_argument('--execute',action='store_true');a=p.parse_args();root=a.root.resolve();out=a.output.resolve()
    require(a.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required');out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,commands=[],reference=[],native=[],headers=[],archives=[],retired=[])
    owned=[];caches=[];code=1;started=time.monotonic()
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*args):return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',s) for s in (a.revision,a.tools_source,a.packet_revision)),'full source/tools/packet pins required')
        require(git('rev-parse','HEAD')==a.revision and git('rev-parse',a.tools_source)==a.tools_source,'source/tools pins differ')
        require(a.packet_revision=='68a1fefef5c4c939e59237fe2b242b5cedcd50f8','original frozen scheme packet required')
        require(a.cc.is_absolute() and a.cc.is_file() and not a.cc.resolve().is_relative_to(root),'system CC required')
        here=root/'surface/tests/inference/package-numeric-schemes'
        frozen=git('ls-tree','-r','--name-only',a.packet_revision,'--',str(here.relative_to(root))).splitlines()
        require(len(frozen)==18,'original eighteen-file packet required')
        for path in frozen:require((root/path).read_bytes()==subprocess.check_output(['git','show',a.packet_revision+':'+path],cwd=root),'frozen packet differs: '+path)
        packet=json.loads((here/'EXPECTED.json').read_text());rows=packet['ordinary_histories'];ordinary=[r for r in rows if r.get('stage') is None];joint=next(r for r in rows if r['id']=='joint-independent-consumer-archives')
        require(packet['schema']=='proposed-public-package-scheme-manual-packet-1' and len(ordinary)==7 and joint['words']==[260],'manual packet shape differs')
        host=root/'surface/tests/scalar-match-value/host.c';host_text=host.read_text()
        # Retain the existing scalar publication observer. Replace its declaration
        # block with the actual emitted header, rather than writing a prototype.
        decl=r'#if VIVE_ARITHMETIC_ARITY == 1\nextern bool vive_arithmetic_run\(uint64_t,uint64_t \*\);\n#elif VIVE_ARITHMETIC_ARITY == 2\nextern bool vive_arithmetic_run\(uint64_t,uint64_t,uint64_t \*\);\n#else\n#error "arithmetic receiver requires one or two scalar inputs"\n#endif'
        require(len(re.findall(decl,host_text))==1,'existing scalar host declaration block differs')
        tools={n:root/'core/.lake/build/bin'/n for n in ('packageCore','surfaceCompiler')};tools.update(cc=a.cc,python=Path(sys.executable).resolve())
        selected=[root/path for path in frozen]+[root/'vive',root/'surface/vive',host,*sorted((root/'core/tools/packages').glob('*.py'))]
        for path in selected:
            rel=str(path.relative_to(root));require(path.read_bytes()==subprocess.check_output(['git','show',a.revision+':'+rel],cwd=root),'tracked source differs: '+rel)
        stats={str(v):stamp(v) for v in [*selected,*tools.values(),Path(__file__).resolve()]}
        tree=out/'owned';tree.mkdir();sources={};packages={};cache_paths={}
        for name in ('library','client_count','client_byte','joint'):
            path=tree/name;path.mkdir();packages[name]=path;sources[name]=(here/name/'source.vive').read_bytes();(path/'source.vive').write_bytes(sources[name]);(path/'vive.toml').write_bytes((here/name/'vive.toml').read_bytes())
            cache_paths[name]=out/('cache-'+name);caches.append(cache_paths[name])
        archive=tree/'scheme-library.vpkg';count_archive=tree/'count-client.vpkg';byte_archive=tree/'byte-client.vpkg'
        (out/'scratch').mkdir();env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',VIVE_PACKAGE_CORE=str(tools['packageCore']),TMPDIR=str(out/'scratch'))
        def guard():
            require(git('rev-parse','HEAD')==a.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/tools','surface/vive','vive',*frozen),'tracked source changed')
            require(all(stamp(Path(path))==s for path,s in stats.items()),'input/tool changed')
        def run(label,argv,expected=0,diagnostic=None):
            guard();argv=list(map(str,argv));item=dict(label=label,argv=argv,expected_exit=expected);start=time.monotonic()
            with subprocess.Popen(argv,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                try:stdout,stderr=child.communicate(timeout=300)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    try:os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    stdout,stderr=child.communicate();item['interrupted']=type(error).__name__
                item.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
            report['commands'].append(item);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save()
            require(item['exit']==expected and not item.get('interrupted') and (diagnostic is None or diagnostic in stdout+'\n'+stderr),label+': unexpected actual status/diagnostic');guard();return stdout
        def command(action,name,*extra):return [root/'vive','package',action,packages[name],'--cache',cache_paths[name],'--cc',a.cc,*extra]
        def absent_library():require(not (packages['library']/'source.vive').exists(),'producer Source unexpectedly available')
        def inspect_archive(label):
            with ZipFile(archive) as z:
                names=z.namelist();image=json.loads(z.read('interface.json'));meta=json.loads(z.read('package.json'))
                require('optimization.json' not in names and not any(n.startswith('bodies/') for n in names),'zero-demand semantic definition depends on optional summaries/bodies')
                require(meta['objects']=={} and image['members']==[],'zero-demand producer unexpectedly has concrete demand')
                logical=list(image['logical'].values());require(len(logical)==1,'one logical producer module required');schemes=logical[0]['sourceSchemes']
                require(len(schemes)==1 and schemes[0]['name']=='maximum' and schemes[0]['origin']=='scheme_library@1/extrema' and isinstance(schemes[0]['source'],str),'required scheme definition missing')
                report['archives'].append(dict(phase=label,sha256=sha(archive),names=names,logical=logical,object_count=len(meta['objects'])));save()
                return logical[0],schemes[0]
        def cli_entry(row):return row['entry'].split('.',1)[1]
        def package_name(row):return 'client_count' if row['entry'].startswith('count_client.') else 'client_byte'
        def symbol(row):return 'vive_private_scheme' if row['entry'].endswith('run_private') else ('vive_count_scheme' if package_name(row)=='client_count' else 'vive_byte_scheme')
        def expected(row,phase):
            ok=row['outer'] if phase!='min' else row.get('min_outer',row['outer']);words=row.get('min_words',row['words']) if phase=='min' else row['words'];return dict(ok=ok,words=words,raw_words=words if ok else [987654321])
        def reference(phase,row):
            absent_library();name=package_name(row);actual=json.loads(run(phase+'-Reference-'+row['id'],command('run',name,'--entry',cli_entry(row),'--inputs',*row['inputs'])));want=expected(row,phase)
            require(exact(actual,dict(status='ok' if want['ok'] else 'err',result=want['words'][0] if want['ok'] else None)),'frozen package Reference status/result differs')
            report['reference'].append(dict(phase=phase,id=row['id'],observed=actual));save()
        def native(phase,name,opt,selected_rows):
            absent_library();work=out/(phase+'-'+name+'-O'+opt);work.mkdir();library=work/'lib.so';header=work/'public.h';owned.append(library)
            run(phase+'-'+name+'-build-O'+opt,command('build',name,'--profile','release','--cflag=-O'+opt,'--header',header,'-o',library))
            text=header.read_text();report['headers'].append(dict(phase=phase,name=name,opt=opt,text=text,sha256=sha(header)));save()
            for sym in dict.fromkeys(symbol(row) for row in selected_rows):
                require(re.search(r'bool\s+'+re.escape(sym)+r'\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*;',text),'actual emitted scalar pointer header differs')
                observer=work/(sym+'.c');observer.write_text(re.sub(decl,lambda _: '#include '+json.dumps(str(header)),host_text,count=1));binary=work/sym;owned.append(binary)
                run(phase+'-'+sym+'-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-DVIVE_ARITHMETIC_ARITY=2','-Dvive_arithmetic_run='+sym,observer,library,'-o',binary])
                for row in selected_rows:
                    if symbol(row)!=sym:continue
                    actual=json.loads(run(phase+'-O'+opt+'-'+row['id'],[binary,*row['inputs']]));require(exact(actual,expected(row,phase)),'native fullword/raw sentinel differs');report['native'].append(dict(phase=phase,opt=opt,id=row['id'],observed=actual));save()
        def clients(phase):
            absent_library()
            for name in ('client_count','client_byte'):
                run(phase+'-'+name+'-check',command('check',name))
                if phase=='max':run(phase+'-'+name+'-warm-check',command('check',name))
            for row in ordinary:reference(phase,row)
            for opt in ('0','2'):
                for name in ('client_count','client_byte'):native(phase,name,opt,[r for r in ordinary if package_name(r)==name])
        forecast=dict(commands=115,expected_zero=114,expected_export_refusal=1,Reference=22,native=44,native_hosts=20,shared_libraries=14,manual_histories=8)
        (out/'plan.json').write_text(json.dumps(dict(revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,forecast=forecast,packet=packet,
            limits=['Fixed incumbent package lowering: package CLI has no --calls option.','Seven client histories repeat at max/min/restored; joint260 is max-only.','Required sourceSchemes remain without optional optimization summaries, selected bodies or producer Source.','Both native build profiles use the actual emitted header. Host and fresh package C compilation use final -O0/-O2 overrides with fixed release Core lowering; previously packed client objects retain their pack configuration at the joint link.','No benchmark, native theorem, archive retention campaign or whole-agent gain.']),indent=2)+'\n')
        report['status']='prepared';save()
        if not a.execute:code=0
        else:
            report['status']='running';run('producer-zero-demand-check',command('check','library'))
            manifest=packages['library']/'vive.toml';original_manifest=manifest.read_bytes();manifest.write_bytes(original_manifest+b'\n[exports]\n"extrema.maximum"="vive_generic_must_refuse"\n')
            try:run('generic-native-export-refused',command('build','library','-o',out/'must-not-exist.so'),1,'unknown or private export extrema.maximum')
            finally:manifest.write_bytes(original_manifest)
            require(not (out/'must-not-exist.so').exists(),'generic scheme acquired native entry')
            run('producer-zero-demand-pack',command('pack','library','--no-summaries','-o',archive));max_bytes=archive.read_bytes();max_logical,max_scheme=inspect_archive('max');(packages['library']/'source.vive').unlink();clients('max')
            for name,path in (('client_count',count_archive),('client_byte',byte_archive)):
                run(name+'-pack',command('pack',name,'--body','*','-o',path));(packages[name]/'source.vive').unlink()
            absent_library();require(all(not (packages[name]/'source.vive').exists() for name in ('client_count','client_byte')),'consumer sources remain available')
            run('joint-archive-check',command('check','joint'))
            actual=json.loads(run('joint-archive-Reference',command('run','joint','--entry','joint.run')));require(exact(actual,dict(status='ok',result=joint['words'][0])),'joint archive collision/value failure');report['reference'].append(dict(phase='joint-max',id=joint['id'],observed=actual));save()
            for opt in ('0','2'):
                work=out/('joint-O'+opt);work.mkdir();library=work/'lib.so';header=work/'public.h';owned.append(library)
                run('joint-build-O'+opt,command('build','joint','--profile','release','--cflag=-O'+opt,'--header',header,'-o',library));text=header.read_text();require(re.search(r'bool\s+vive_joint_scheme\s*\(\s*uint64_t\s*\*\s*\w+\s*\)\s*;',text),'actual zero-input joint header differs');report['headers'].append(dict(phase='joint',opt=opt,text=text));save()
                observer=work/'host.c';observer.write_text('#include '+json.dumps(str(header))+'\n#include <stdio.h>\n#include <inttypes.h>\nint main(void) { struct {volatile uint64_t before; uint64_t value; volatile uint64_t after;} out={UINT64_C(1234605616436508552),UINT64_C(987654321),UINT64_C(9833440827789222417)}; bool ok=vive_joint_scheme(&out.value); if(out.before!=UINT64_C(1234605616436508552)||out.after!=UINT64_C(9833440827789222417)) return 5; printf("{\\"ok\\":%s,\\"words\\":[",ok?"true":"false"); if(ok) printf("%"PRIu64,out.value); printf("],\\"raw_words\\":[%"PRIu64"]}\\n",out.value); return 0;}\n')
                binary=work/'host';owned.append(binary);run('joint-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types',observer,library,'-o',binary]);actual=json.loads(run('joint-native-O'+opt,[binary]));require(exact(actual,dict(ok=True,words=joint['words'],raw_words=joint['words'])),'joint native collision/value failure');report['native'].append(dict(phase='joint-max',opt=opt,id=joint['id'],observed=actual));save()
            for name in ('client_count','client_byte'):(packages[name]/'source.vive').write_bytes(sources[name])
            (packages['library']/'source.vive').write_bytes((here/'controls/library-min.vive').read_bytes());run('producer-min-pack',command('pack','library','--no-summaries','-o',archive));min_logical,min_scheme=inspect_archive('min');require(exact({k:v for k,v in min_logical.items() if k!='sourceSchemes'},{k:v for k,v in max_logical.items() if k!='sourceSchemes'}) and min_scheme['name']==max_scheme['name'] and min_scheme['origin']==max_scheme['origin'] and min_scheme['source']!=max_scheme['source'],'header-preserving min definition mutation differs');(packages['library']/'source.vive').unlink();clients('min')
            archive.write_bytes(max_bytes);require(archive.read_bytes()==max_bytes,'original archive bytes not restored');inspect_archive('restored');clients('restored')
            require((len(report['commands']),len(report['reference']),len(report['native']),len(owned))==(115,22,44,34),'focused package matrix incomplete');require(Counter(v['exit'] for v in report['commands'])=={0:114,1:1},'actual status vector differs');guard();report.update(status='passed',counts=forecast);code=0
    except (Exception,KeyboardInterrupt) as error:report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            try:
                for path in owned:
                    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(out),'owned native cleanup boundary');s=path.stat();report['retired'].append(dict(path=str(path),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(path)));path.unlink()
                report['retired_absent']=all(not path.exists() for path in owned)
                for cache in caches:
                    if cache.exists():require(cache.parent==out and not cache.is_symlink(),'cache cleanup boundary');shutil.rmtree(cache)
            except Exception as error:report.update(status='failed',cleanup_failure=str(error));code=1
        else:report['retained_outputs']=[str(path) for path in owned if path.exists()]
        report['seconds']=time.monotonic()-started;save();(out/'actual.exit').write_text(str(code)+'\n');(out/'summary.json').write_text(json.dumps(dict(status=report['status'],actual_exit=code,counts=report.get('counts'),retired_absent=report.get('retired_absent'),seconds=report['seconds']),indent=2)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code

if __name__=='__main__':raise SystemExit(main())
