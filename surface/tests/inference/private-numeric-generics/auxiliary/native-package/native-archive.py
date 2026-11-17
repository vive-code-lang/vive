"""Bounded concrete native wrappers and repeated source-independent archive reuse."""
import argparse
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

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
AUX=HERE.parent
HOST=HERE.parents[1]/'arithmetic/host.c'
ORIGINAL='56f6bb86b9cadd00b1ef9f02898e35e3f9230405'
CONSUMER='''module native_auxiliary_consumer;
import template_auxiliary as a;
pub pick_count(flag:Bool)->a.Count { return a.pick_count(flag); }
pub adjusted(value:a.Byte,extra:a.Count)->a.Byte { return a.adjusted(value,extra); }
'''
MANIFEST='''[package]
name="auxiliary_archive_consumer"
version="1"
[dependencies]
auxiliary_templates={artifact="../candidate.vpkg"}
[[module]]
name="native_auxiliary_consumer"
surface=["source.vive"]
[exports]
"native_auxiliary_consumer.pick_count"="vive_archive_pick"
"native_auxiliary_consumer.adjusted"="vive_archive_adjust"
'''
ENTRIES={'pick_count':dict(arity=1,suffix='pick'),'adjusted':dict(arity=2,suffix='adjust')}


def publication(row):
    # Frozen decimal word strings are exact transport, never arithmetic oracles.
    return dict(ok=row['ok'],words=[int(x) for x in row['words']],raw_words=[int(x) for x in row['raw_words']])



def require(value,message):
    if not value:raise ValueError(message)


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def tree_bytes(path):
    files=[p for p in path.rglob('*') if p.is_file()]
    return dict(bytes=sum(p.stat().st_size for p in files),allocated=sum(p.stat().st_blocks*512 for p in files),files=len(files))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('output','package-core','cc'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('revision','tools-source','packet-revision'):parser.add_argument('--'+name,required=True)
    parser.add_argument('--execute',action='store_true')
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],observations=[],retired=[],mutations=[]);code=1
    own_files=[];caches=[];provider=out/'provider';offline=out/'provider-offline'
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full revision/tool/packet pins required')
        require(git('rev-parse','HEAD')==args.revision,'HEAD differs')
        require(git('rev-parse',args.tools_source)==args.tools_source,'unknown declared tool source')
        for tool in (args.package_core,args.cc):require(tool.is_absolute() and tool.is_file(),'absolute prebuilt packageCore/system C compiler required')
        args.package_core=args.package_core.resolve();args.cc=args.cc.resolve()
        frozen=json.loads((HERE/'NATIVE-ARCHIVE.json').read_text())
        require(frozen['original_source_revision']==ORIGINAL,'frozen source/packet pins differ')
        require(frozen['phases']==['source-release','archive-cold','archive-reuse'] and len(frozen['histories'])==4,'exact bounded matrix required')
        selected=[HERE/'native-archive.py',HERE/'NATIVE-ARCHIVE.json',HERE/'vive.toml',AUX/'candidate.vive',AUX/'CASES.json',HOST,ROOT/'vive',*[ROOT/'core/tools/packages'/name for name in ('build.py','admission.py','distribution.py','cache.py')]]
        blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'input differs from revision: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in ('vive.toml','NATIVE-ARCHIVE.json'):
            path=HERE/name
            require(path.read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+path.relative_to(ROOT).as_posix()],cwd=ROOT),'frozen native packet differs: '+name)
        manifest=(HERE/'vive.toml').read_bytes()
        source=subprocess.check_output(['git','show',ORIGINAL+':'+(AUX/'candidate.vive').relative_to(ROOT).as_posix()],cwd=ROOT)
        require(source==(AUX/'candidate.vive').read_bytes(),'original Source differs')
        require((AUX/'CASES.json').read_bytes()==subprocess.check_output(['git','show',ORIGINAL+':'+(AUX/'CASES.json').relative_to(ROOT).as_posix()],cwd=ROOT),'original frozen cases differ')
        cases=json.loads((AUX/'CASES.json').read_text())
        for row in frozen['histories']:
            old=next(r for r in cases['rows'] if r['entry']==row['entry'] and r['inputs']==row['inputs'])
            require(old['id']==row['id'] and publication(old['native'])==publication(row['expected']),'original independent auxiliary oracle differs')
        provider.mkdir();(provider/'vive.toml').write_bytes(manifest);(provider/'source.vive').write_bytes(source)
        consumer=out/'consumer';consumer.mkdir();(consumer/'vive.toml').write_text(MANIFEST);(consumer/'source.vive').write_text(CONSUMER)
        host=out/'host.c';host.write_bytes(HOST.read_bytes())
        source_lib=out/'source.so';consumer_lib=out/'consumer.so';archive=out/'candidate.vpkg'
        source_cache=out/'source-cache';consumer_cache=out/'consumer-cache';caches=[source_cache,consumer_cache]
        own_files=[source_lib,consumer_lib,archive]
        def package(action,pkg,cache,*extra):
            return list(map(str,[ROOT/'vive','package',action,pkg,'--cache',cache,'--profile','release','--cc',args.cc,*extra]))
        commands=[]
        def add(label,argv,expected=None):commands.append(dict(id=label,argv=list(map(str,argv)),expected_exit=0,expected=expected))
        add('source-build',package('build',provider,source_cache,'--emit-dir',out/'source-c','-o',source_lib))
        def hosts(phase,library,directory,prefix):
            for entry,meta in ENTRIES.items():
                symbol=prefix+meta['suffix'];binary=out/(phase+'-'+entry);own_files.append(binary)
                add(phase+'-host-'+entry,[args.cc,'-std=c11','-O2','-DVIVE_ARITHMETIC_ARITY='+str(meta['arity']),'-Dvive_arithmetic_run='+symbol,host,library,'-o',binary])
                commands[-1]['prototype']=dict(symbol=symbol,arity=meta['arity'],directory=str(directory))
        def observe(phase,binary_prefix):
            for row in frozen['histories']:
                add(phase+'-observe-'+row['id'],[out/(binary_prefix+'-'+row['entry']),*row['inputs']],publication(row['expected']))
        hosts('source',source_lib,out/'source-c','vive_auxiliary_')
        observe('source','source')
        add('pack',package('pack',provider,source_cache,'-o',archive))
        add('archive-cold-build',package('build',consumer,consumer_cache,'--emit-dir',out/'archive-cold-c','-o',consumer_lib))
        hosts('archive',consumer_lib,out/'archive-cold-c','vive_archive_')
        observe('archive-cold','archive')
        add('archive-reuse-build',package('build',consumer,consumer_cache,'--emit-dir',out/'archive-reuse-c','-o',consumer_lib))
        observe('archive-reuse','archive')
        require(len(commands)==20,'exact twenty-command plan required')
        guarded=['core','surface/tools','surface/vive','vive',*blobs]
        immutable=[*selected,args.package_core,args.cc,Path(sys.executable).resolve(),host,consumer/'vive.toml',consumer/'source.vive']
        identities={str(p):dict(sha256=sha(p),stat=(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns)) for p in immutable}
        archive_sha=None
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--',*guarded),'guarded source changed')
            for path,row in identities.items():
                p=Path(path);s=p.stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==tuple(row['stat']),'tool/input changed: '+path)
            if archive_sha is not None:require(sha(archive)==archive_sha,'archive bytes changed')
            place=offline if offline.exists() else provider
            require((place/'source.vive').read_bytes()==source and (place/'vive.toml').read_bytes()==manifest,'owned provider Source/manifest changed')
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,package_packet_revision=args.packet_revision,input_blobs=blobs,
                  inputs=identities,frozen=frozen,commands=commands,consumer_source=CONSUMER,consumer_manifest=MANIFEST,
                  native_profiles='package release/O3 and observation host O2 only; no native dev comparison',
                  archive_policy='exact bytes frozen after pack; original provider path absent during both consumer builds')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='prepared',revision=args.revision,tools_source_declared=args.tools_source,input_blobs=blobs);save();guard()
        if not args.execute:code=0
        else:
            report['status']='running';save();env=dict(os.environ,VIVE_PACKAGE_CORE=str(args.package_core),PYTHONDONTWRITEBYTECODE='1')
            for step in commands:
                guard()
                if step['id'].startswith('archive-'):require(not provider.exists() and offline.exists(),'provider Source is not offline')
                if 'prototype' in step:
                    proto=step['prototype'];symbol=proto['symbol'];directory=Path(proto['directory'])
                    parameters=[r'uint64_t\s+\w+']*proto['arity']+[r'uint64_t\s*\*\s*\w+']
                    pattern=r'\bbool\s+'+re.escape(symbol)+r'\s*\(\s*'+r'\s*,\s*'.join(parameters)+r'\s*\)\s*\{'
                    matches=[str(p) for p in directory.glob('*.c') if re.search(pattern,p.read_text())]
                    require(len(matches)==1,'actual bool word'+str(proto['arity'])+'/out-pointer prototype differs: '+symbol)
                    report.setdefault('prototypes',[]).append(dict(**proto,files=matches));save()
                row=dict(**step);start=time.monotonic()
                with subprocess.Popen(step['argv'],cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                    try:stdout,stderr=child.communicate(timeout=600)
                    except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                        os.killpg(child.pid,signal.SIGKILL);stdout,stderr=child.communicate();row['timeout_or_interrupt']=type(error).__name__
                    row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-start)
                report['commands'].append(row);(out/(step['id']+'.stdout')).write_text(stdout);(out/(step['id']+'.stderr')).write_text(stderr);save()
                require(not row.get('timeout_or_interrupt') and row['exit']==0,step['id']+': unexpected actual child exit '+str(row['exit']))
                if step['expected'] is not None:
                    actual=json.loads(stdout);row['observed']=actual
                    require(actual==step['expected'],step['id']+': literal full native publication differs')
                    report['observations'].append(dict(id=step['id'],actual=actual))
                elif step['argv'][:2]==[str(ROOT/'vive'),'package']:
                    row['observed']=json.loads(stdout)
                # The C compiler has no JSON protocol: its actual status and
                # raw stdout/stderr above are the complete observation.
                if step['id']=='pack':
                    archive_sha=sha(archive)
                    with ZipFile(archive) as packed:
                        info=json.loads(packed.read('package.json'));interface=json.loads(packed.read('interface.json'))
                    require(info['format']=='vive-core-package-1' and info['objects'],'standard native archive has no objects')
                    # Internal member layout is observational here, not an
                    # invented archive-schema or generic-privacy proof oracle.
                    encoded=[]
                    if isinstance(interface,dict) and isinstance(interface.get('members'),list):
                        for member in interface['members']:
                            sig=member.get('signature') if isinstance(member,dict) else None
                            if isinstance(sig,dict) and isinstance(sig.get('name'),str) and 'mixed_instance_' in sig['name']:
                                encoded.append({key:sig.get(key) for key in ('name','isPrivate','params')})
                    (out/'archive-package.json').write_text(json.dumps(info,indent=2)+'\n');(out/'archive-interface.json').write_text(json.dumps(interface,indent=2)+'\n')
                    report['archive']=dict(sha256=archive_sha,bytes=archive.stat().st_size,encoded_member_observations=encoded,
                                           member_shape_policy='observational only; standard package reader and real consumer decide admission',objects=len(info['objects']))
                    provider.rename(offline);report['mutations'].append(dict(action='provider-source-offline',path=str(provider),offline=str(offline)));save()
                guard();save()
            require(len(report['commands'])==20 and len(report['observations'])==12,'incomplete native/archive gate')
            require(sum(o['actual']['ok'] is True for o in report['observations'])==9 and sum(o['actual']['ok'] is False for o in report['observations'])==3,'native publication counts differ')
            require(sha(archive)==archive_sha,'archive changed across repeated reuse')
            report['archive']['sha256_after_reuse']=sha(archive)
            offline.rename(provider);report['source_restored']=(provider/'source.vive').read_bytes()==source;require(report['source_restored'],'provider bytes not restored');guard()
            report.update(status='passed',counts=dict(commands=20,exit0=20,native_observations=12,reused_histories=4,true_observations=9,false_observations=3,library_paths=2,host_executables=4));code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if offline.exists() and not provider.exists():
            offline.rename(provider);report['source_restored']=(provider/'source.vive').read_bytes()==source
        if report['status']=='passed':
            for path in own_files:
                if path.exists():
                    require(path.parent==out and not path.is_symlink(),'owned file cleanup boundary differs')
                    st=path.stat();item=dict(path=str(path),bytes=st.st_size,allocated=st.st_blocks*512);path.unlink();item['absent']=not path.exists();report['retired'].append(item)
            for cache in caches:
                if cache.exists():
                    require(cache.parent==out and not cache.is_symlink(),'owned cache cleanup boundary differs')
                    item=dict(path=str(cache),**tree_bytes(cache));shutil.rmtree(cache);item['absent']=not cache.exists();report['retired'].append(item)
        else:report['retained_outputs']=[str(p) for p in [*own_files,*caches] if p.exists()]
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
