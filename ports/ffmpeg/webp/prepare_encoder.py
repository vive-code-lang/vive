"""Build FFmpeg 8.1.1 with libwebp 1.6.0 for independent public-option comparisons."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import urllib.request

LIBWEBP='4fa21912338357f89e4fd51cf2368325b59e9bd9'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--reference',type=Path,required=True,help='reference directory prepared by prepare.py')
    p.add_argument('-j',type=int,default=6)
    args=p.parse_args();base=args.reference.resolve()
    ff=base/'src-stock';src=base/('libwebp-'+LIBWEBP);build=base/'webp-build';prefix=base/'webp-install'
    if not src.exists():
        archive=base/'libwebp.tar.gz'
        if not archive.exists():
            with urllib.request.urlopen('https://codeload.github.com/webmproject/libwebp/tar.gz/'+LIBWEBP) as r, archive.with_suffix('.part').open('wb') as f:
                shutil.copyfileobj(r,f)
            archive.with_suffix('.part').replace(archive)
        with tarfile.open(archive) as f: f.extractall(base,filter='data')
    options=['-DBUILD_SHARED_LIBS=OFF','-DCMAKE_BUILD_TYPE=Release','-DCMAKE_INSTALL_PREFIX='+str(prefix)]
    options.extend('-DWEBP_BUILD_'+n+'=OFF' for n in ('CWEBP','DWEBP','ANIM_UTILS','GIF2WEBP','IMG2WEBP','VWEBP','WEBPINFO'))
    subprocess.run(['cmake','-S',src,'-B',build,*options],check=True)
    subprocess.run(['cmake','--build',build,'-j'+str(args.j)],check=True)
    subprocess.run(['cmake','--install',build],check=True)
    target=base/'stock-enc';target.mkdir(exist_ok=True)
    env=dict(os.environ,PKG_CONFIG_PATH=str(prefix/'lib/pkgconfig'),GIT_CEILING_DIRECTORIES=str(base))
    flags=['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug','--disable-ffplay',
           '--enable-ffmpeg','--enable-ffprobe','--enable-protocol=file,pipe',
           '--enable-demuxer=image2,image2pipe,image_webp_pipe,rawvideo','--enable-parser=webp',
           '--enable-decoder=webp,rawvideo','--enable-libwebp','--pkg-config-flags=--static',
           '--enable-encoder=rawvideo,libwebp,libwebp_anim','--enable-muxer=framecrc,rawvideo,image2,image2pipe,webp',
           '--enable-filter=scale,format']
    subprocess.run([ff/'configure',*flags],cwd=target,env=env,check=True)
    subprocess.run(['make','-j'+str(args.j),'ffmpeg','ffprobe'],cwd=target,env=env,check=True)


if __name__=='__main__': main()
