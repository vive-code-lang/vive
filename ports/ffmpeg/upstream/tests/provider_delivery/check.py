"""Qualify external, co-compiled and deliberately substituted workers in actual FFmpeg."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
sys.path.insert(0,str(PORT))
from avformat.protocols.check import observer
from upstream.media_build import apply_patches, configure_providers, symbols
from upstream.packages.protocol_registry import package as registry
from upstream.packages.protocol_uri import package as uri
from upstream.packages.protocol_url_context import package as context
from upstream.provider_install import install


def run(args, **kwargs):
    return subprocess.run(args,check=True,**kwargs)


def check(source: Path, core: Path, compiler: Path, cc: str, out: Path, jobs: int):
    out.mkdir(parents=True,exist_ok=True)
    src=out/'src';packages=(registry,uri,context)
    if not src.exists():
        shutil.copytree(source,src,symlinks=True,ignore=shutil.ignore_patterns('.git'))
    features={p.feature:p.upstream_patch for p in packages}
    patches=[PORT/p.patch for p in packages]
    apply_patches(source,src,out,features=features,patches=patches)
    provider_flags=configure_providers(src/'configure',features,packages)
    callers={p.caller:p.roots for p in packages}
    data=out/'input';data.write_bytes(b'Vive media')
    modes=('external','co-compiled','substituted')

    def build(mode):
        target=out/mode;target.mkdir(exist_ok=True)
        link=target/'link';link.mkdir(exist_ok=True)
        chosen=packages
        if mode=='substituted':
            (unit, original),=registry.co_compiled
            module,names,trusted=original.groups[0]
            eq='url_registry_equal'
            variant=replace(original, groups=((module,tuple(n for n in names if n!=eq),trusted),
                                               (HERE/'substitute.vive',(eq,),())),
                            procedures={eq:'hide_protocol_class'})
            chosen=(replace(registry,co_compiled=((unit,variant),)),uri,context)
        delivery='external' if mode=='external' else 'co-compiled'
        manifest=install(chosen,PORT,link,compiler,cc,core/'runtime',jobs,delivery=delivery)
        flags=['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug',
               '--disable-network','--disable-programs','--enable-avformat','--enable-avcodec',
               '--enable-avutil','--enable-protocol=file,data',f'--cc={cc}',
               '--extra-cflags=-I'+str(link/'provider-headers'),'--extra-ldflags=-L'+str(link)]
        if not shutil.which('nasm') and not shutil.which('yasm'):
            flags.append('--disable-x86asm')
        flags+=provider_flags
        with (target/'compile.log').open('w') as log:
            run([src/'configure',*flags],cwd=target,stdout=log,stderr=log)
            run(['make','-j'+str(jobs),'libavformat/libavformat.a','libavcodec/libavcodec.a',
                 'libavutil/libavutil.a'],cwd=target,stdout=log,stderr=log)
        evidence={}
        imports=symbols(target,'vive',callers=callers,packages=chosen,manifest=manifest,local_evidence=evidence,jobs=jobs)
        if delivery=='external' and evidence:
            raise AssertionError(evidence)
        if delivery=='co-compiled':
            assert set(evidence)=={registry.caller,context.caller}
            assert not imports[registry.caller] and not imports[context.caller]
        assert set(imports[uri.caller])=={'vive_'+root for root in uri.roots}
        exe=observer(target,target/'observe',link,cc,HERE/'observe.c')
        observed=subprocess.check_output([exe,data],text=True).strip()
        expected=('0' if mode=='substituted' else '1')+' http://host/z 10 4 Vive 0'
        if expected!=observed:
            raise ValueError((mode,observed,expected))
        if mode=='co-compiled':
            invalid=deepcopy(manifest)
            entry=next(x['co_compiled'][0] for x in invalid['providers'] if x['feature']==registry.feature)
            entry['checked']=str(target/'different-generated-header.h')
            try:symbols(target,'vive',callers=callers,manifest=invalid)
            except ValueError as e:assert 'did not compile its checked input' in str(e),e
            else:raise AssertionError('an unrelated generated header received local credit')
            # Available to configure, this public alias has no call site in avio.c.
            unused={context.caller:[*context.roots,'url_context_scheme']}
            try:symbols(target,'vive',callers=unused,manifest=manifest)
            except ValueError as e:assert 'vive_url_context_scheme' in str(e),e
            else:raise AssertionError('an unused local alias received caller credit')
        if mode=='external':
            missing=dict(callers);missing[uri.caller]=[*uri.roots,'missing_external']
            try:symbols(target,'vive',callers=missing,manifest=manifest)
            except RuntimeError as e:assert 'missing_external' in str(e),e
            else:raise AssertionError('a missing external root received credit')
        return mode,{"observed":observed,"imports":imports,"co_compiled":evidence}
    # Configure rewrites the common source only in prepare, before mode builds.
    with ThreadPoolExecutor() as pool:
        reports=dict(pool.map(build,modes))
    (out/'results.json').write_text(json.dumps(reports,indent=2)+'\n')
    print('Public URL lookup, resolved paths and file reads matched in both delivery modes. '
          'Replacing only the embedded predicate hid the file protocol class with the original '
          'archive still installed. The audit rejected an unrelated dependency, an uncalled local alias and a missing external root.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',required=True,type=Path)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--core',type=Path,default=PORT.parents[1]/'core')
    p.add_argument('--native',type=Path);p.add_argument('--cc',default=os.environ.get('CC','clang'))
    p.add_argument('-j','--jobs',type=int,default=os.cpu_count() or 1)
    args=p.parse_args();core=args.core.resolve()
    check(args.source.resolve(),core,(args.native or core/'.lake/build/bin/nativeC').resolve(),args.cc,args.out.resolve(),args.jobs)
