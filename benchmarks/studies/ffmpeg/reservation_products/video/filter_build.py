# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build the registered Stack, Tile and Untile graphs against one matched FFmpeg n8.1.1."""
import fcntl
import json
from pathlib import Path
import shutil
import subprocess
import sys

from benchmarks.source_patches import apply_patch, source_cache
from .build import call, compile_unit, recipe, toolchain

HERE=Path(__file__).resolve().parent
FLAGS=['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug','--disable-network',
       '--disable-ffplay','--disable-x86asm','--enable-ffmpeg','--enable-protocol=file,pipe',
       '--enable-decoder=rawvideo','--enable-encoder=rawvideo','--enable-demuxer=rawvideo',
       '--enable-muxer=rawvideo','--enable-filter=buffer,buffersink,hstack,vstack,xstack,tile,untile,format,scale']


def base(args):
    root=args.cache/'historical/video-filter-base';root.mkdir(parents=True,exist_ok=True)
    source=args.tools.get('ffmpeg-source',root/'source')
    build=root/'build';build.mkdir(exist_ok=True)
    with (root/'build.lock').open('w') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if not (source/'configure').is_file():
            source.mkdir(parents=True,exist_ok=True)
            call(['tar','xf',args.archive,'--strip-components=1','-C',source])
        if not (build/'ffmpeg').is_file():
            call([source/'configure',*FLAGS,'--cc='+args.cc],build)
            call(['make','-j'+str(args.jobs),'ffmpeg'],build)
    return source,build


def link(build,argv,out,driver,member=None,provider=None):
    cmd=[a for a in argv if not (a.startswith('fftools/') and a.endswith('.o'))]
    cmd.insert(1,str(driver))
    if member is not None:
        i=next(i for i,a in enumerate(cmd) if a in ('-lavfilter','libavfilter/libavfilter.a'))
        cmd[i:i+1]=[str(member),cmd[i],str(provider)]
    cmd[cmd.index('-o')+1]=str(out)
    call(cmd,build)


def product_directory(study, sources, dest):
    if dest.name == 'stock':
        return dest
    role = study.manifest.get('arm_sources', {}).get(dest.name, 'port')
    patch = study.source(sources, role)/'ports/ffmpeg'/study.manifest['package']/'ffmpeg.patch'
    flag = '--include=libavfilter/' + study.manifest['filter_object'] + '.c'
    probes = [(dest/'source', patch, flag)] if patch.is_file() else []
    return source_cache(dest, 'registered', probes)


def build(study,args):
    source,compiled=base(args)
    argv=recipe(compiled,'ffmpeg_g','libavfilter/libavfilter.a')
    root=study.output(args.cache);root.mkdir(parents=True,exist_ok=True)
    driver=root/'resident.o'
    call([args.cc,'-O2','-I',compiled,'-I',source,'-c',study.directory/'registered.c','-o',driver])
    verify=root/'verify.o'
    call([args.cc,'-O2','-DVIVE_GRAPH_VERIFY=1','-I',compiled,'-I',source,'-c',study.directory/'registered.c','-o',verify])
    for arm in args.arm or study.manifest['arms']:
        out=product_directory(study, args.sources, root/arm);out.mkdir(parents=True,exist_ok=True)
        role=study.manifest.get('arm_sources',{}).get(arm,'port')
        snapshot=study.source(args.sources,role)
        member=library=None
        if arm!='stock':
            issuer=study.manifest.get('arm_issuers',{}).get(arm,arm)
            native,sdk=toolchain(args,issuer)
            provider=out/'providers';key='filter_'+study.id
            call([sys.executable,HERE/'provider.py',snapshot,provider,issuer,native,sdk,args.cc,key])
            library,=map(Path,json.loads((provider/'libraries.json').read_text()))
            obj=study.manifest['filter_object'];original='libavfilter/'+obj+'.c'
            overlay=out/'source';(overlay/'libavfilter').mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source/original,overlay/original)
            patch=snapshot/'ports/ffmpeg'/study.manifest['package']/'ffmpeg.patch'
            apply_patch(overlay, patch, '--include=' + original)
            member=out/(obj+'.o')
            compile_unit(compiled,source,obj,overlay/original,member,[provider/key,provider/key/'include'],
                         [study.manifest['macro']],'libavfilter')
        link(compiled,argv,out/'registered',driver,member,library)
        link(compiled,argv,out/'verify',verify,member,library)
        (out/'product.json').write_text(json.dumps({'arm':arm,'source':study.manifest['sources'][role]['revision'],
            'ffmpeg':'n8.1.1','filter':study.id,'issuer':None if arm=='stock' else issuer},indent=2)+'\n')
