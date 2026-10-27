"""Build the standalone checked player with a real SDL2 audio device."""
import argparse
import os
import platform
from pathlib import Path
import shlex
import subprocess

HERE=Path(__file__).resolve().parent
PORT=HERE.parent
ROOT=PORT.parents[1]
CORE=ROOT/'core'
EXPORTS={
    HERE/'timing.vive': ('play_audio_layout','play_seek_frame','play_wave_seek_bound','play_event_range','play_audio_tick','play_audio_drain'),
    HERE/'duration.vive': ('play_duration',),
    PORT/'wav_container.vive': ('wav_container_start','wav_ds64_size','wav_ds64','wav_stream_step',
                                'wav_wire_audio','wav_rifx_format'),
    PORT/'wav.vive': ('wav_format_layout',),
    PORT/'wav_pcm.vive': ('wav_pcm_convert',),
    PORT/'flac_stream.vive': ('flac_stream_start','flac_stream_block','flac_stream_layout','flac_stream_packet'),
    PORT/'flac.vive': ('flac_frame',),
}
VIDEO_EXPORTS={
    HERE/'video.vive': ('play_video_stamp','play_video_seek_tick','play_video_window'),
    PORT/'y4m.vive': ('y4m_select','y4m_size','y4m_plane','y4m_packet','y4m_frame','y4m_seek'),
}


def sdl_flags(prefix):
    env=os.environ.copy()
    if prefix:
        env['PKG_CONFIG_PATH']=str(prefix/'lib/pkgconfig')+os.pathsep+env.get('PKG_CONFIG_PATH','')
    version=subprocess.check_output(['pkg-config','--modversion','sdl2'],env=env,text=True).strip()
    if not version.startswith('2.'): raise RuntimeError('SDL2 is required')
    flags=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','sdl2'],env=env,text=True))
    if prefix: flags += ['-Wl,-rpath,'+str(prefix/'lib')]
    return flags,version


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--native-c',type=Path,default=CORE/'.lake/build/bin/nativeC')
    ap.add_argument('--out',type=Path,default=ROOT/'.research-cache/ffmpeg/vive-play')
    ap.add_argument('--sdl-prefix',type=Path)
    ap.add_argument('--reference-dir',type=Path,help='FFmpeg reference for native video on hosts without a qualified checked converter')
    ap.add_argument('--audio-only',action='store_true',help='omit video and all color conversion objects')
    ap.add_argument('--cc',default=os.environ.get('CC','cc'))
    ap.add_argument('--sanitize',action='store_true')
    a=ap.parse_args()
    out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
    sdl,version=sdl_flags(a.sdl_prefix.resolve() if a.sdl_prefix else None)
    flags=['-std=c11','-O1' if a.sanitize else '-O2','-I',str(CORE/'runtime')]
    if a.sanitize: flags += ['-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
    objects=[]
    exports=dict(EXPORTS)
    hosts=[HERE/'player.c',HERE/'source.c',HERE/'pull.c',PORT/'flac_stream.c']
    extra=[]
    checked_color=platform.system()=='Darwin' and platform.machine()=='arm64'
    mode='audio only'
    if not a.audio_only and (checked_color or a.reference_dir):
        exports.update(VIDEO_EXPORTS);hosts.append(HERE/'video.c');flags+=['-DVIVE_PLAY_VIDEO']
        if checked_color:
            exports[PORT/'swscale/planar.vive']=('sws_planar_rgb',)
            hosts.append(HERE/'color_checked.c');flags+=['-DVIVE_PLAY_CHECKED_COLOR']
            mode='checked planar RGB'
        else:
            ref=a.reference_dir.resolve();stock=ref/'stock';hosts.append(HERE/'color_native.c')
            flags+=['-I',str(stock),'-I',str(ref/'ff-src')]
            cfg=dict(line.split('=',1) for line in (stock/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
            libs=('swscale','avutil')
            extra+=[stock/('lib'+lib)/('lib'+lib+'.a') for lib in libs]
            for lib in libs:extra+=shlex.split(cfg['EXTRALIBS-'+lib])
            mode='native libswscale fallback'
    for module,entries in exports.items():
        for entry in entries:
            c=out/(entry+'.c');obj=c.with_suffix('.o')
            with c.open('w') as f:
                subprocess.run([a.native_c.resolve(),'export',module,entry,'vive_'+entry],stdout=f,check=True)
            subprocess.run([a.cc,*flags,'-c',c,'-o',obj],check=True)
            objects.append(obj)
    exe=out/'vive-ffplay'
    subprocess.run([a.cc,*flags,*hosts,*objects,*extra,*sdl,'-pthread','-lm','-o',exe],check=True)
    print(f'{exe} (SDL {version}; {mode})')


if __name__=='__main__':
    main()
