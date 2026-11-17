"""Author an unencrypted two-title Blu-ray for the registered URL checks."""
import argparse
from pathlib import Path
import shutil
import subprocess


def make_disc(out, ffmpeg, tsmuxer):
    out.mkdir(exist_ok=True,parents=True)
    disc=out/'disc'
    for title,seconds,color in ((0,182,'black'),(7,189,'blue')):
        root=out/str(title);root.mkdir(exist_ok=True)
        second=root/'second.m2v'
        subprocess.run([ffmpeg,'-nostdin','-loglevel','error','-y','-f','lavfi','-i',
                        f'color=c={color}:s=1280x720:r=24','-frames:v','24',
                        '-c:v','mpeg2video','-g','24','-f','mpeg2video',second],check=True)
        stream=root/'track.m2v'
        with stream.open('wb') as f:
            gop=second.read_bytes()
            for i in range(seconds):f.write(gop)
        meta=root/'disc.meta'
        meta.write_text(f'MUXOPT --blu-ray --mplsOffset={title} --m2tsOffset={title} --auto-chapters=1\nV_MPEG-2, "{stream}", fps=24\n')
        with (root/'author.log').open('w') as log:
            subprocess.run([tsmuxer,meta,root/'volume'],stdout=log,stderr=log,check=True)
        src=root/'volume'
        if title==0:shutil.copytree(src,disc,dirs_exist_ok=True)
        else:
            for subdir in ('PLAYLIST','CLIPINF','STREAM','BACKUP/PLAYLIST','BACKUP/CLIPINF'):
                for item in (src/'BDMV'/subdir).glob(f'{title:05d}.*'):
                    shutil.copyfile(item,disc/'BDMV'/subdir/item.name)
    return disc


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('out',type=Path)
    p.add_argument('--ffmpeg',default='ffmpeg');p.add_argument('--tsmuxer',default='tsMuxeR');args=p.parse_args()
    print(make_disc(args.out.resolve(),args.ffmpeg,args.tsmuxer))
