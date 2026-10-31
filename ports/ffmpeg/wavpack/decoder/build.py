"""Build the actual FFmpeg WavPack decoder with its registered Vive callbacks."""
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
from avutil.local_exports import embed_exports
from pcm.codec.build import SAN
from upstream.build import prepare

ROOTS = {'../channels': ('wv_channel_info',), '../records': ('wv_record',), 'frames': ('wv_block_extent', 'wv_plane_extent', 'wv_receive', 'wv_packet_view'),
         'dsd': ('wv_dsd_copy', 'wv_dsd_fast', 'wv_dsd_high'),
         'pcm_output': ('wv_extra_checksum', 'wv_integer_sample', 'wv_float_sample'),
         'residual': ('wv_residual',), 'predictor': ('wv_predict',), 'fields': ('wv_term_fields', 'wv_weight_fields', 'wv_history_fields', 'wv_median_fields', 'wv_hybrid_fields'), 'metadata': ('wv_integer_fields', 'wv_float_fields', 'wv_dsd_fields', 'wv_metadata_finish'), 'unpack': ('wv_pcm_unpack',), 'block': ('wv_block_header', 'wv_block_mode', 'wv_block_rate', 'wv_block_channel'), '../rates': ('wv_custom_rate',), 'planes': ('wv_render_planes',), 'lifetime': ('wv_flush_state','wv_reset_refs', 'wv_copy_thread', 'wv_finish_thread', 'wv_open_pool', 'wv_add_block', 'wv_close_state'), 'layout': ('wv_setup_frame',), 'scan': ('wv_scan_fields',), 'decode': ('wv_require_block','wv_reset_buffers','wv_decode_status')}


def decoder_archive(out, native, cc, runtime, sources=HERE, outline=False):
    out.mkdir(parents=True, exist_ok=True)
    objects = []
    for module, roots in ROOTS.items():
        src = sources / (module + '.vive')
        for root in roots:
            c = out / (root + '.c')
            args = [native, 'export', src, root, 'vive_' + root]
            if module in ('layout','lifetime','scan','decode') or root in ('wv_receive','wv_render_planes'):
                args += ['--trust-foreign-module', src]
            if module in ('layout','decode'):
                args += ['--trust-foreign-module', sources/'lifetime.vive']
            with c.open('wb') as f:
                subprocess.run(args, cwd=runtime.parent, stdout=f, check=True)
            obj = c.with_suffix('.o')
            subprocess.run([cc, '-O3', '-std=c11', '-fPIC', '-I', runtime, '-c', c, '-o', obj], check=True)
            objects.append(obj)
    archive = out / 'libvive_wavpack_decode.a'
    subprocess.run(['ar', 'rcs', archive, *objects], check=True)
    sample_headers(out, native, runtime, sources, outline)
    return archive


def pcm_headers(link, native, runtime, sources, outline=False):
    """Embed the checked numerical loop in the original FFmpeg caller."""
    for name in ('wv_unpack_exports.h','wv_unpack_registered.h'):
        shutil.copyfile(HERE/name,link/name)
    if not outline:
        embed_exports(link/'wv_unpack_registered.h',native,runtime,
                      'VIVE_WV_UNPACK_ROOTS','wv_unpack_exports.h',[(sources/'unpack.vive',ROOTS['unpack'],())])


def sample_headers(link, native, runtime, sources, outline=False):
    pcm_headers(link,native,runtime,sources,outline)
    for name in ('wv_block_exports.h','wv_block_registered.h'):
        shutil.copyfile(HERE/name,link/name)
    if not outline:
        embed_exports(link/'wv_block_registered.h',native,runtime,
                      'VIVE_WV_BLOCK_ROOTS','wv_block_exports.h',[(sources/'block.vive',ROOTS['block'],()),
                      (sources.parent/'rates.vive',ROOTS['../rates'],())])


def build(a):
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src, ff = out / ('src-' + a.mode), out / a.mode
    ff.mkdir(exist_ok=True)
    prepare(src, a.archive.resolve())
    flags = ['--disable-everything', '--disable-autodetect', '--disable-debug', '--disable-doc',
             '--disable-network', '--disable-ffplay', '--enable-zlib', '--enable-ffmpeg', '--enable-ffprobe',
             '--enable-protocol=file,pipe,md5', '--enable-demuxer=wv,matroska,wav',
             '--enable-muxer=pcm_s8,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,wav,wv,matroska,md5,framecrc,framemd5,rawvideo,null',
             '--enable-decoder=wavpack,pcm_s8,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,mjpeg,png',
             '--enable-encoder=rawvideo,pcm_s8,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le',
             '--enable-filter=aresample,aformat,anull,atrim', '--cc=' + a.cc]
    if a.decoder_only:
        flags += ['--disable-demuxer=wv', '--disable-demuxer=matroska']
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    cflags = list(SAN) if a.sanitize else []
    ldflags = cflags.copy()
    make = ['make', f'-j{a.jobs}']
    if a.mode == 'vive':
        patch = HERE / 'registered.patch'
        if subprocess.run(['git', 'apply', '--check', '--reverse', patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(['git', 'apply', patch], cwd=src, env=env, check=True)
        link = out / 'link'
        link.mkdir(exist_ok=True)
        cc = a.cc
        if a.sanitize:
            wrapper = link / 'cc-instrumented'
            wrapper.write_text('#!/bin/sh\nexec ' + shlex.join([cc, *SAN]) + ' "$@"\n')
            wrapper.chmod(0o755)
            cc = str(wrapper)
        core = a.core.resolve()
        lib = decoder_archive(link, core/'.lake/build/bin/nativeC', cc, core/'runtime', outline=a.outline_samples)
        make += ['--eval', f'ffmpeg_g ffprobe_g: .EXTRA_PREREQS += {lib}']
        flags += ['--enable-libvive-wavpack-decode']
        cflags += ['-I' + str(link), '-I' + str(HERE)]
        ldflags += ['-L' + str(link)]
    if cflags:
        flags += ['--extra-cflags=' + ' '.join(cflags), '--extra-ldflags=' + ' '.join(ldflags)]
    if not (ff / 'config.h').exists():
        subprocess.run([src / 'configure', *flags], cwd=ff, env=env, check=True)
    subprocess.run([*make, 'ffmpeg', 'ffprobe'], cwd=ff, env=env, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('stock', 'vive'))
    for key in ('out', 'archive', 'core'):
        parser.add_argument('--' + key, type=Path, required=True)
    parser.add_argument('--cc', default=os.getenv('CC', 'gcc'))
    parser.add_argument('--sanitize', action='store_true')
    parser.add_argument('--decoder-only', action='store_true')
    parser.add_argument('--outline-samples', action='store_true')
    parser.add_argument('-j', '--jobs', type=int, default=2)
    build(parser.parse_args())
