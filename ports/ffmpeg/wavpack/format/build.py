"""Build the original FFmpeg WV file format with checked block and packet ownership."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from pcm.codec.build import SAN
from upstream.build import prepare
from avutil.local_exports import archive_exports
from wavpack.decoder import build as decoder

ROOTS = {'header': ('wv_file_probe','wv_file_block','wv_file_parameters','wv_file_cookie'),
         'input': ('wv_file_packet_prefix','wv_file_open','wv_file_read','wv_file_close')}


def format_archive(out, native, cc, runtime, sources=HERE):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE/'wv_file_exports.h', out/'wv_file_exports.h')
    groups = [(sources/(module+'.vive'), names, () if module == 'header' else (sources/'input.vive',)) for module,names in ROOTS.items()]
    return archive_exports(out,native,runtime,cc,'wv_file_exports.h','libvive_wv_format.a',groups,
                           value_roots=('wv_file_block',))


def apply(src, patch, env):
    if subprocess.run(['git','apply','--check','--reverse',patch],cwd=src,env=env,capture_output=True).returncode:
        subprocess.run(['git','apply',patch],cwd=src,env=env,check=True)


def build(a):
    out=a.out.resolve(); src,ff=out/('src-'+a.mode),out/a.mode;ff.mkdir(parents=True,exist_ok=True)
    prepare(src,a.archive.resolve());env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(out))
    cfg=['--disable-everything','--disable-autodetect','--disable-debug','--disable-doc','--disable-network',
         '--disable-ffplay','--enable-zlib','--enable-ffmpeg','--enable-ffprobe','--enable-protocol=file,pipe,md5',
         '--enable-demuxer=wv,matroska,wav','--enable-muxer=pcm_s8,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,wav,wv,matroska,md5,framecrc,framemd5,rawvideo,null',
         '--enable-decoder=wavpack,pcm_s8,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,mjpeg,png',
         '--enable-encoder=rawvideo,pcm_s8,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le',
         '--enable-filter=aresample,aformat,anull,atrim','--cc='+a.cc]
    if a.format_only: cfg.append('--disable-decoder=wavpack')
    flags=list(SAN) if a.sanitize else [];ldflags=flags.copy();make=['make',f'-j{a.jobs}']
    if a.mode=='vive':
        link=out/'link';link.mkdir(exist_ok=True);cc=a.cc
        if a.sanitize:
            wrap=link/'cc-instrumented';wrap.write_text('#!/bin/sh\nexec '+shlex.join([cc,*SAN])+' "$@"\n');wrap.chmod(0o755);cc=str(wrap)
        apply(src,HERE/'registered.patch',env)
        core = a.core.resolve()
        native = core / '.lake/build/bin/nativeC'
        runtime = core / 'runtime'
        lib = format_archive(link, native, cc, runtime)
        cfg+=['--enable-libvive-wv-format'];flags+=['-I'+str(link),'-I'+str(HERE)];ldflags+=['-L'+str(link)];archives=[lib]
        if a.checked_decoder:
            apply(src, decoder.HERE / 'registered.patch', env)
            archives.append(decoder.decoder_archive(link, native, cc, runtime))
            flags+=['-I'+str(decoder.HERE)];cfg+=['--enable-libvive-wavpack-decode']
        make+=['--eval','ffmpeg_g ffprobe_g: .EXTRA_PREREQS += '+' '.join(str(p) for p in archives)]
    if flags:cfg+=['--extra-cflags='+' '.join(flags),'--extra-ldflags='+' '.join(ldflags)]
    if not (ff/'config.h').exists():subprocess.run([src/'configure',*cfg],cwd=ff,env=env,check=True)
    subprocess.run([*make,'ffmpeg','ffprobe'],cwd=ff,env=env,check=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=('stock','vive'))
    for key in ('out','archive','core'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--cc',default=os.getenv('CC','gcc'));p.add_argument('--sanitize',action='store_true')
    exclusive=p.add_mutually_exclusive_group();exclusive.add_argument('--checked-decoder',action='store_true');exclusive.add_argument('--format-only',action='store_true')
    p.add_argument('-j','--jobs',type=int,default=1);build(p.parse_args())
