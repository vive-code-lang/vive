"""Build the original SDL2 FFplay with optional checked clock and delay policy."""
import argparse
import os
import shutil
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PORT=HERE.parents[1]
sys.path.insert(0,str(PORT))
from avutil.local_exports import archive_exports
from upstream.build import prepare

FLAGS=['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug','--disable-network',
       '--enable-sdl2','--enable-ffplay','--enable-ffmpeg','--enable-ffprobe','--enable-protocol=file,pipe',
       '--enable-demuxer=wav,nut,matroska,mov,image_jpeg_pipe,flac,yuv4mpegpipe,rawvideo,pcm_s16le',
       '--enable-muxer=wav,nut,matroska,flac,yuv4mpegpipe,pcm_s16le','--enable-encoder=pcm_s16le,rawvideo,ffv1,flac',
       '--enable-decoder=pcm_s16le,rawvideo,ffv1,flac,opus,adpcm_ima_wav,mjpeg,wrapped_avframe','--enable-parser=flac,opus,mjpeg',
       '--enable-filter=abuffer,abuffersink,aresample,aformat,ashowinfo,buffer,buffersink,format,scale,showinfo,anull,null']
PATCHES = (HERE / "ffmpeg.patch", HERE / "state.patch")
NUMERIC=('play_clock_read','play_clock_set','play_clock_sync','play_clock_master','play_target_delay','play_frame_duration')
STATE = ('play_clock_sample', 'play_clock_follow', 'play_clock_stamp', 'play_clock_speed', 'play_clock_initialize', 'play_clock_master_value', 'play_clock_adjust', 'play_clock_video_pts')
PROCS = tuple(root for root in NUMERIC if root not in ("play_clock_read", "play_clock_sync", "play_target_delay")) + STATE


def timing_library(link, native, runtime, cc, header, source, comparisons, procedures, flags=(), extra_groups=()):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(header, link / header.name)
    # FFmpeg uses these floating-point options in both player builds. Ambient
    # expressions inherit native contraction; the rest of Core stays strict.
    ffmpeg_flags = ("-O3", "-fno-math-errno", "-fno-signed-zeros")
    return archive_exports(link, native, runtime, cc, header.name, "lib" + header.stem + ".a",
                           [(source, procedures, (source, comparisons)), *extra_groups], (*ffmpeg_flags, *flags))


def library(link, native, runtime, cc, source=None, flags=()):
    source = Path(source or HERE / "clock.vive")
    state = HERE / "state.vive"
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "ffplay_clock_state.h", link / "ffplay_clock_state.h")
    extra = ((state, STATE, (state, source, source.with_name("compare.vive"),
                             runtime.parent / "std/ambient_f64.vive")),)
    return timing_library(link, native, runtime, cc, HERE / "vive_ffplay_clock.h",
                          source, source.with_name("compare.vive"), NUMERIC, flags, extra)


def build(a):
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    src,product=out/('src-'+a.mode),out/a.mode;prepare(src,a.archive);product.mkdir(exist_ok=True)
    flags=[*FLAGS,'--cc='+a.cc];env=os.environ|{'GIT_CEILING_DIRECTORIES':str(out)}
    if a.mode=='vive':
        link=out/'link';core=a.core.resolve();library(link,core/'.lake/build/bin/nativeC',core/'runtime',a.cc)
        for patch in PATCHES:
            if subprocess.run(['git','apply','--reverse','--check',patch],cwd=src,env=env,capture_output=True).returncode:
                subprocess.run(['git','apply',patch],cwd=src,env=env,check=True)
        flags+=['--enable-version3','--enable-libvive-ffplay-clock',f'--extra-cflags=-I{HERE}',f'--extra-ldflags=-L{link}']
    subprocess.run([src/'configure',*flags],cwd=product,env=env,check=True)
    subprocess.run(['make',f'-j{a.jobs}','ffplay','ffmpeg','ffprobe'],cwd=product,env=env,check=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=('stock','vive'))
    for k in ('archive','out'):p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--core',type=Path,default=PORT.parents[1]/'core');p.add_argument('--cc',default='cc');p.add_argument('-j',dest='jobs',type=int,default=1)
    build(p.parse_args())
