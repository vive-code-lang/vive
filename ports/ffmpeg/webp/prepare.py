"""Build the pinned FFmpeg VP8L decoder and run its upstream lossless WebP FATE cases."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.request

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'upstream'))
from build import CACHE, prepare

FILES=('rgb_lossless.webp','rgb_lena_lossless.webp','rgba_lossless.webp','dual_transform.webp')
TARGETS=('webp-rgb-lossless','webp-rgb-lena-lossless','webp-rgb-lena-lossless-rgb24',
         'webp-rgba-lossless','webp-rgb-lossless-palette-predictor')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--archive',type=Path,default=CACHE/'n8.1.1.tar.gz')
    p.add_argument('-j',type=int,default=6)
    args=p.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    src=out/'src-stock';prepare(src,args.archive.resolve());target=out/'stock';target.mkdir(exist_ok=True)
    samples=out/'fate-suite';folder=samples/'webp';folder.mkdir(parents=True,exist_ok=True)
    for name in FILES:
        path=folder/name
        if path.exists(): continue
        with urllib.request.urlopen('https://fate-suite.ffmpeg.org/webp/'+name) as r, path.with_suffix('.part').open('wb') as f:
            shutil.copyfileobj(r,f)
        path.with_suffix('.part').replace(path)
    env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(out))
    flags=['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug','--disable-ffplay',
           '--enable-ffmpeg','--enable-ffprobe','--enable-protocol=file,pipe',
           '--enable-demuxer=image2,image2pipe,image_webp_pipe,rawvideo','--enable-parser=webp',
           '--enable-decoder=webp,rawvideo','--enable-encoder=rawvideo,pcm_s16le',
           '--enable-muxer=framecrc,rawvideo,image2,image2pipe,webp','--enable-filter=scale,format',
           '--samples='+str(samples)]
    subprocess.run([src/'configure',*flags],cwd=target,env=env,check=True)
    subprocess.run(['make',f'-j{args.j}','ffmpeg','ffprobe',*('fate-'+n for n in TARGETS)],cwd=target,env=env,check=True)
    for name in TARGETS:
        assert (target/'tests/data/fate'/(name+'.rep')).read_text().split(':')[:2]==[name,'0']


if __name__=='__main__':main()
