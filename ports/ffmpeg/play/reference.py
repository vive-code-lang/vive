"""Build the pinned, unmodified FFplay application against an isolated SDL2."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from urllib.request import urlretrieve

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from reference import RELEASE, REVISION

SDL_VERSION='2.32.10'
SDL_COMMIT='5d249570393f7a37e037abf22cd6012a4cc56a71'
FF_CONFIG=['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug',
    '--disable-network','--disable-programs','--enable-ffplay','--enable-sdl2','--enable-protocol=file,pipe,fd',
    '--enable-demuxer=wav,flac,yuv4mpegpipe',
    '--enable-decoder=pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,pcm_s16be,pcm_s24be,pcm_s32be,flac,rawvideo',
    '--enable-parser=flac','--enable-filter=abuffer,abuffersink,aresample,aformat,ashowinfo,buffer,buffersink,format,scale,showinfo','--cc=cc']


def env_for(prefix):
    env=os.environ.copy()
    for name,sub in [('PKG_CONFIG_PATH','lib/pkgconfig'),('LD_LIBRARY_PATH','lib'),('DYLD_LIBRARY_PATH','lib')]:
        env[name]=str(prefix/sub)+(os.pathsep+env[name] if env.get(name) else '')
    return env


def unpack(archive, dest):
    dest.mkdir(exist_ok=True,parents=True)
    subprocess.run(['tar','-xzf',archive,'--strip-components=1','-C',dest],check=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',type=Path,default=ROOT/'.research-cache/ffmpeg/ffplay-reference')
    ap.add_argument('--ffmpeg-tar',type=Path,default=ROOT/'.research-cache/ffmpeg/n8.1.1.tar.gz')
    ap.add_argument('--sdl-tar',type=Path)
    ap.add_argument('--sdl-prefix',type=Path,help='existing SDL2 installation; otherwise build the pinned source')
    ap.add_argument('--jobs',type=int,default=6)
    a=ap.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    prefix=a.sdl_prefix.resolve() if a.sdl_prefix else out/'sdl'
    if not a.sdl_prefix:
        archive=a.sdl_tar or out/f'SDL-{SDL_VERSION}.tar.gz'
        if not archive.exists(): urlretrieve(f'https://codeload.github.com/libsdl-org/SDL/tar.gz/{SDL_COMMIT}',archive)
        src=out/'sdl-src'
        if not (src/'CMakeLists.txt').exists(): unpack(archive,src)
        build=out/'sdl-build'
        subprocess.run(['cmake','-S',src,'-B',build,'-G','Ninja','-DCMAKE_BUILD_TYPE=Release',
                        '-DCMAKE_INSTALL_PREFIX='+str(prefix),'-DSDL_SHARED=ON','-DSDL_STATIC=OFF','-DSDL_TEST=OFF'],check=True)
        subprocess.run(['cmake','--build',build,'--parallel',str(a.jobs)],check=True)
        subprocess.run(['cmake','--install',build],check=True)
    env=env_for(prefix)
    actual=subprocess.check_output(['pkg-config','--modversion','sdl2'],env=env,text=True).strip()
    if actual!=SDL_VERSION: raise SystemExit(f'FFplay control requires SDL {SDL_VERSION}, found {actual}')
    if not a.ffmpeg_tar.exists():
        a.ffmpeg_tar.parent.mkdir(parents=True,exist_ok=True)
        urlretrieve(f'https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{REVISION}',a.ffmpeg_tar)
    src=out/'ff-src';build=out/'stock'
    if not (src/'configure').exists(): unpack(a.ffmpeg_tar,src)
    if (src/'RELEASE').read_text().strip()!=RELEASE: raise SystemExit('wrong FFmpeg release')
    # Prevent the upstream version script from labeling an archive with the
    # enclosing Vive checkout's unrelated Git revision.
    (src/'VERSION').write_text(RELEASE+'\n')
    build.mkdir(exist_ok=True)
    subprocess.run([src/'configure',*FF_CONFIG],cwd=build,env=env,check=True)
    subprocess.run(['make',f'-j{a.jobs}','ffplay'],cwd=build,env=env,check=True)
    banner=subprocess.run([build/'ffplay','-version'],env=env,capture_output=True,text=True,check=True).stdout.splitlines()[0]
    if not banner.startswith('ffplay version '+RELEASE+' '): raise SystemExit(banner)
    print(banner, f'; SDL {actual}')


if __name__=='__main__':
    main()
