"""Compile the historical Layer I/II provider and install it in the FFmpeg release."""
import json
import os
from pathlib import Path
import random
import shlex
import shutil
import struct
import subprocess
import sys
from time import perf_counter_ns
from urllib.request import urlopen

HERE=Path(__file__).resolve().parent
FLAGS=['--disable-autodetect','--disable-everything','--disable-doc','--disable-debug','--disable-ffplay',
       '--enable-protocol=file,pipe','--enable-parser=mpegaudio,mpegvideo',
       '--enable-demuxer=mp3,mpegts,avi,mxf,wav,pcm_s16le,pcm_f32le,rawvideo',
       '--enable-muxer=mp2,mp3,wav,pcm_s16le,pcm_s32le,pcm_f32le,md5,crc,framecrc,framemd5,null,mxf,avi,mpegts,rawvideo',
       '--enable-decoder=mp1,mp1float,mp2,mp2float,mp3,mp3float,pcm_s16le,pcm_f32le,rawvideo,mpeg2video',
       '--enable-encoder=mp2,mp2fixed,pcm_s16le,pcm_s32le,pcm_f32le,rawvideo,mpeg2video,wrapped_avframe',
       '--enable-filter=aresample,aformat,atrim,anull,format,scale,null','--enable-bsf=extract_extradata']


def media(root,stock,overrides):
    root.mkdir(exist_ok=True)
    for key,url in [('iso-layer1','https://samples.ffmpeg.org/A-codecs/mp1-sample.mp1'),
                    ('xdcam','https://fate-suite.ffmpeg.org/mpeg2/xdcam8mp2-1s_small.ts')]:
        target=root/key
        if not target.exists():
            if key in overrides:
                shutil.copyfile(overrides[key],target)
            else:
                with urlopen(url,timeout=60) as response:
                    target.write_bytes(response.read())
    extracted=root/'fate-layer2'
    if not extracted.exists():
        subprocess.run([stock,'-v','error','-i',root/'xdcam','-map','0:a:0','-c','copy','-f','mp2',extracted],check=True)
    generated=root/'encoder-layer2'
    if not generated.exists():
        rng=random.Random(279)
        pcm=root/'source.s16'
        pcm.write_bytes(b''.join(struct.pack('<hh',rng.randint(-24575,24575),rng.randint(-24575,24575))
                                 for _ in range(44100*3)))
        subprocess.run([stock,'-v','error','-f','s16le','-ar','44100','-ac','2','-i',pcm,'-ar','44100',
                        '-c:a','mp2','-b:a','128k','-f','mp2',generated],check=True)


def provider(tree,core,native,out,cc):
    sys.path.insert(0,str(tree/'ports/ffmpeg'))
    os.environ['VIVE_STDLIB']=str(tree/'core/std')
    from mpaudio.layers.build import library
    runtime=out/'runtime';shutil.copytree(core/'runtime',runtime,dirs_exist_ok=True)
    shutil.copyfile(tree/'core/runtime/ambient_f32.h',runtime/'ambient_f32.h')
    library(out,native,cc,runtime)


def prepare(study,args):
    from benchmarks.studies.ffmpeg.reservation_products.upstream import source
    selected=set(args.arm or ('git',))
    tree=study.source(args.sources,'port')
    for origin in ('git','official'):
        area=study.output(args.cache)/origin
        archive=args.archive if origin=='git' else args.tools.get('official-archive')
        for arm in ('stock','checked'):
            if origin not in selected and f'{origin}-{arm}' not in selected:
                continue
            root=area/arm;root.mkdir(parents=True,exist_ok=True)
            receipt=root/'registered.json'
            if not receipt.exists():
                start=perf_counter_ns()
                checked=arm=='checked'
                src=source(archive,root/'src',[tree/'ports/ffmpeg/mpaudio/layers/ffmpeg.patch'] if checked else [])
                prefix=root/'prefix';sdk=root/'sdk';sdk.mkdir(exist_ok=True)
                options=[*FLAGS,'--cc='+args.cc,'--prefix='+str(prefix)]
                with (root/'build.log').open('w') as log:
                    if checked:
                        lib=root/'provider';lib.mkdir(exist_ok=True)
                        subprocess.run([sys.executable,HERE/'build.py',tree,args.core,args.native_c,lib,args.cc],
                                       stdout=log,stderr=subprocess.STDOUT,check=True)
                        options+=['--enable-version3','--enable-libvive-mpa-layers',
                                  '--extra-cflags=-I'+str(lib),'--extra-ldflags=-L'+str(lib)]
                    if not (sdk/'ffbuild/config.mak').exists():
                        subprocess.run([src/'configure',*options],cwd=sdk,stdout=log,stderr=subprocess.STDOUT,check=True)
                    subprocess.run(['make','-j'+str(args.jobs),'install'],cwd=sdk,stdout=log,stderr=subprocess.STDOUT,check=True)
                    if checked:
                        shutil.copyfile(lib/'libvive_mpa_layers.a',prefix/'lib/libvive_mpa_layers.a')
                    env={**os.environ,'PKG_CONFIG_PATH':str(prefix/'lib/pkgconfig')}
                    flags=shlex.split(subprocess.check_output(['pkg-config','--static','--cflags','--libs','libavformat','libavcodec','libavutil'],env=env,text=True))
                    subprocess.run([args.cc,'-O2',HERE/'client.c','-o',root/'avcodec-client',*flags],
                                   stdout=log,stderr=subprocess.STDOUT,check=True)
                    shutil.copy2(prefix/'bin/ffmpeg',root/'ffmpeg')
                receipt.write_text(json.dumps({'profile':f'mpeg-layers-{origin}-{arm}','ffmpeg_revision':study.manifest['ffmpeg_revision'],
                    'port_base':study.manifest['sources']['port']['revision'] if checked else None,
                    'core_revision':(args.core.parent/'revision').read_text().strip() if checked else None,
                    'cold_build_ns':perf_counter_ns()-start,'archive':str(archive),'cc':args.cc},indent=2)+'\n')
            if arm=='stock':
                media(area/'inputs',root/'ffmpeg',args.inputs)
            print(origin,arm,root,flush=True)


if __name__=='__main__':
    tree,core,native,out,cc=sys.argv[1:]
    provider(Path(tree),Path(core),Path(native),Path(out),cc)
