"""Build the selected original FFmpeg WavPack encoder with checked residual words."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from pcm.codec.build import SAN
from upstream.build import prepare


def encoder_archive(out, native, cc, runtime, source=HERE):
    out.mkdir(parents=True, exist_ok=True)
    header = 'wv_encode_exports.h'
    shutil.copyfile(HERE/header, out/header)
    groups = [(source/'residual.vive', ('wv_encode_words',), ()),
              (source/'saved.vive', ('wv_save_originals', 'wv_copy_saved_samples'), (source/'saved.vive',)),
              (source/'scan.vive', ('wv_scan_integer',), ()),
              (source/'input.vive', ('wv_fill_input',), ()),
              (source/'extra.vive', ('wv_pack_extra_integer',), ()),
              (source/'float.vive', ('wv_scan_float', 'wv_pack_extra_float'), ()),
              (source/'profile.vive', ('wv_encoder_profile',), ()),
              (source/'frames.vive', ('wv_encoder_block', 'wv_encoder_frame'), (source/'frames.vive', source/'plane.vive')),
              (source/'header.vive', ('wv_block_preamble','wv_block_extra_info'), ()),
              (source/'prime.vive', ('wv_prime_words',), ()),
              (source/'joint.vive', ('wv_prepare_joint','wv_joint_samples'), (source/'joint.vive',source/'plane.vive')),
              (source/'pool.vive', ('wv_term_planes','wv_search_planes','wv_close_work_planes'), (source/'pool.vive',source/'plane.vive')),
              (source/'coefficients.vive', ('wv_term_weights',), ()),
              (source/'entropy.vive', ('wv_entropy_record',), ()),
              (source/'history.vive', ('wv_history_record',), ()),
              (source/'score.vive', ('wv_search_score',), ())]
    return archive_exports(out, native, runtime, cc, header, 'libvive_wavpack_encode.a', groups, flags=('-O3',))


def library(out, core, cc, source=HERE):
    return encoder_archive(out, core/'.lake/build/bin/nativeC', cc, core/'runtime', source)


def build(a):
    root=a.out.resolve();src=root/('src-'+a.mode);ff=root/a.mode;ff.mkdir(parents=True,exist_ok=True)
    prepare(src,a.archive.resolve())
    flags=['--disable-everything','--disable-autodetect','--disable-debug','--disable-doc',
           '--disable-network','--disable-ffplay','--enable-zlib','--enable-ffmpeg','--enable-ffprobe',
           '--enable-protocol=file,pipe,md5','--enable-demuxer=wv,matroska,wav,pcm_u8,pcm_s16le,pcm_s32le,pcm_f32le',
           '--enable-muxer=wv,wav,matroska,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,framecrc,framemd5,md5,null',
           '--enable-decoder=wavpack,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le',
           '--enable-encoder=wavpack,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le',
           '--enable-filter=aresample,aformat,anull,atrim','--cc='+a.cc]
    env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(root));cflags=list(SAN) if a.sanitize else [];ldflags=cflags.copy()
    make=['make',f'-j{a.jobs}']
    if a.mode=='vive':
        patch=HERE/'registered.patch'
        if subprocess.run(['git','apply','--check','--reverse',patch],cwd=src,capture_output=True,env=env).returncode:
            subprocess.run(['git','apply',patch],cwd=src,check=True,env=env)
        link=root/'link';link.mkdir(exist_ok=True);cc=a.cc
        if a.sanitize:
            wrapper=link/'cc-instrumented';wrapper.write_text('#!/bin/sh\nexec '+shlex.join([cc,*SAN])+' "$@"\n');wrapper.chmod(0o755);cc=str(wrapper)
        lib=library(link,a.core,cc);flags+=['--enable-libvive-wavpack-encode'];cflags+=['-I'+str(link),'-I'+str(HERE)];ldflags+=['-L'+str(link)]
        make+=['--eval',f'ffmpeg_g ffprobe_g: .EXTRA_PREREQS += {lib}']
    if cflags:flags+=['--extra-cflags='+' '.join(cflags),'--extra-ldflags='+' '.join(ldflags)]
    if not (ff/'config.h').exists():subprocess.run([src/'configure',*flags],cwd=ff,env=env,check=True)
    subprocess.run([*make,'ffmpeg','ffprobe'],cwd=ff,env=env,check=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=('stock','vive'))
    for key in ('archive','out','core'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--cc',default='gcc');p.add_argument('--sanitize',action='store_true');p.add_argument('-j','--jobs',type=int,default=1)
    build(p.parse_args())
