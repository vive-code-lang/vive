"""Build stock FFmpeg n8.1.1 or the opt-in checked CPU transpose filter."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1]/'core'
sys.path.insert(0,str(PORT/'upstream'))
from build import CACHE, prepare

CONFIG = ['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug',
          '--disable-ffplay','--enable-ffmpeg','--enable-ffprobe','--enable-version3',
          '--enable-protocol=file,pipe,md5','--enable-demuxer=rawvideo,image2,nut',
          '--enable-muxer=rawvideo,framecrc,nut','--enable-encoder=rawvideo,wrapped_avframe,pcm_s16le',
          '--enable-decoder=rawvideo,pgmyuv','--enable-filter=transpose,scale,format,buffer,buffersink,vflip']


def library(out, native, runtime, cc, source):
    out.mkdir(parents=True,exist_ok=True)
    c=out/'transpose.c'; obj=out/'transpose.o'
    with c.open('wb') as dest:
        subprocess.run([native,'export',source,'transpose_slice','vive_transpose_slice'],stdout=dest,check=True)
    subprocess.run([cc,'-std=c11','-O3','-fPIC','-I',runtime,'-c',c,'-o',obj],check=True)
    subprocess.run(['ar','rcs',out/'libvive_transpose.a',obj],check=True)


def build(args, mode):
    out=args.out.resolve(); out.mkdir(parents=True,exist_ok=True)
    src=out/('src-'+mode); target=out/mode
    prepare(src,args.archive.resolve()); target.mkdir(exist_ok=True)
    env=dict(os.environ,GIT_CEILING_DIRECTORIES=os.pathsep.join([str(out),str(src.resolve().parent)]))
    flags=[*CONFIG,'--cc='+args.cc]
    if mode=='vive':
        link=out/'link'
        library(link,args.native_c.resolve(),args.runtime.resolve(),args.cc,args.source.resolve())
        patch=HERE/'transpose.patch'
        if subprocess.run(['git','apply','--reverse','--check',patch],cwd=src,env=env,capture_output=True).returncode:
            subprocess.run(['git','apply',patch],cwd=src,env=env,check=True)
        flags+=['--enable-libvive-transpose','--extra-cflags=-I'+str(HERE),'--extra-ldflags=-L'+str(link)]
    subprocess.run([src/'configure',*flags],cwd=target,env=env,check=True)
    make=['make','-j'+str(args.jobs)]
    if mode=='vive':
        # FFmpeg's link command names the external archive, but its dependency
        # graph does not. Relink the two tools when rebuilding a checked source.
        make+=['-W','libavfilter/libavfilter.a']
    subprocess.run([*make,'ffmpeg','ffprobe'],cwd=target,env=env,check=True)
    version=subprocess.check_output([target/'ffmpeg','-version'],text=True).splitlines()[0]
    if not version.startswith('ffmpeg version 8.1.1 '):
        raise RuntimeError(f'expected the pinned FFmpeg 8.1.1 release, found {version}')
    return target


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mode',choices=('stock','vive','both'),default='both')
    p.add_argument('--out',type=Path,default=CACHE/'transpose')
    p.add_argument('--archive',type=Path,default=CACHE/'n8.1.1.tar.gz')
    p.add_argument('--native-c',type=Path,default=CORE/'.lake/build/bin/nativeC')
    p.add_argument('--runtime',type=Path,default=CORE/'runtime')
    p.add_argument('--source',type=Path,default=HERE/'transpose.vive')
    p.add_argument('--cc',default=os.environ.get('CC','cc'))
    p.add_argument('-j','--jobs',type=int,default=min(os.cpu_count() or 1,8))
    args=p.parse_args()
    for arm in ('stock','vive') if args.mode=='both' else (args.mode,):
        print(build(args,arm))
