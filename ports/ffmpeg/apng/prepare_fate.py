"""Build the pinned stock and registered APNG binaries and run their seven upstream FATE targets."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))

from check import FATE_FILES, FATE_TARGETS

sys.path.insert(0,str(HERE.parent/'upstream'))
import png_build


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--archive',type=Path,default=png_build.CACHE/'n8.1.1.tar.gz')
    p.add_argument('--native-c',type=Path,default=png_build.REPO/'core/.lake/build/bin/nativeC')
    p.add_argument('--cc',default='cc');p.add_argument('-j',type=int,default=6)
    args=p.parse_args(); out=args.out.resolve(); samples=out/'fate-suite'; folder=samples/'apng'; folder.mkdir(parents=True,exist_ok=True)
    for name in FATE_FILES:
        asset=folder/name
        if asset.exists(): continue
        with urllib.request.urlopen('https://fate-suite.ffmpeg.org/apng/'+name) as response, asset.with_suffix('.part').open('wb') as f:
            shutil.copyfileobj(response,f)
        asset.with_suffix('.part').replace(asset)
    # FATE's FRAMECRC conditional requires PCM_S16LE_ENCODER even for video.
    png_build.FLAGS.extend(['--enable-encoder=pcm_s16le','--samples='+str(samples)])
    for mode in ('stock','vive'):
        target=png_build.build(out,args.archive.resolve(),mode,args.native_c.resolve(),args.cc,args.j)
        subprocess.run(['make',f'-j{args.j}','fate-apng','fate-lavf-apng','fate-copy-apng','KEEP_FILES=1'],cwd=target,check=True)
        for name in FATE_TARGETS:
            assert (target/'tests/data/fate'/(name+'.rep')).read_text().split(':')[:2]==[name,'0']


if __name__=='__main__': main()
