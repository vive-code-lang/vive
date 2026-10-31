"""Build FFmpeg's registered raw WavPack writer from the selected checked source."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from pcm.codec.build import SAN
from upstream.build import prepare

ROOTS=('wv_mux_samples','wv_mux_packet','wv_mux_trailer')


def mux_archive(out, native, cc, runtime, source=HERE):
    out.mkdir(parents=True,exist_ok=True)
    header='wv_mux_exports.h';shutil.copyfile(HERE/header,out/header)
    src=source/'write.vive'
    return archive_exports(out,native,runtime,cc,header,'libvive_wv_mux.a',
                           [(src,ROOTS,(src,))])


def build(a):
    root=a.out.resolve();root.mkdir(parents=True,exist_ok=True)
    src=root/('src-'+a.mode);ff=root/a.mode;ff.mkdir(exist_ok=True);prepare(src,a.archive)
    flags=['--disable-everything','--disable-autodetect','--disable-debug','--disable-doc',
           '--disable-network','--disable-ffplay','--enable-zlib','--enable-ffmpeg','--enable-ffprobe',
           '--enable-protocol=file,pipe,md5',
           '--enable-demuxer=wv,matroska,wav,pcm_s16le,pcm_s32le',
           '--enable-muxer=wv,wav,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,framecrc,framemd5,md5,null',
           '--enable-decoder=wavpack,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le',
           '--enable-encoder=wavpack,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le',
           '--enable-filter=aresample,aformat,anull,atrim','--cc='+a.cc]
    env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(root))
    cflags=list(SAN) if a.sanitize else [];ldflags=cflags.copy();make=['make',f'-j{a.jobs}']
    if a.mode=='vive':
        from wavpack.format.build import apply
        apply(src,HERE/'registered.patch',env)
        link=root/'link';link.mkdir(exist_ok=True);compiler=a.cc
        if a.sanitize:
            wrapper=link/'cc-instrumented';wrapper.write_text('#!/bin/sh\nexec '+shlex.join([a.cc,*SAN])+' "$@"\n')
            wrapper.chmod(0o755);compiler=str(wrapper)
        archive = mux_archive(link, a.core / '.lake/build/bin/nativeC', compiler, a.core / 'runtime')
        flags.append('--enable-libvive-wv-mux')
        cflags+=['-I'+str(link),'-I'+str(HERE)];ldflags+=['-L'+str(link)]
        make+=['--eval','ffmpeg_g ffprobe_g: .EXTRA_PREREQS += '+str(archive)]
    if cflags:flags+=['--extra-cflags='+' '.join(cflags),'--extra-ldflags='+' '.join(ldflags)]
    if not (ff/'config.h').exists():subprocess.run([src/'configure',*flags],cwd=ff,env=env,check=True)
    subprocess.run([*make,'ffmpeg','ffprobe'],cwd=ff,env=env,check=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=('stock','vive'))
    for n in ('out','archive','core'):p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--cc',default='gcc');p.add_argument('--sanitize',action='store_true')
    p.add_argument('-j','--jobs',type=int,default=1);build(p.parse_args())
