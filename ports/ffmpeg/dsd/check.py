"""Check DSD filter arithmetic, persistent history and in-place output against pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from upstream.avclient import client_link


def oracle(stock, link, directory):
    directory.mkdir(parents=True,exist_ok=True)
    binary=directory/'dsd-oracle'
    cmd=client_link(stock)
    i=cmd.index('ffprobe_g')
    cmd[i:i+1]=[binary,'-std=c17','-O2','-DHAVE_AV_CONFIG_H','-I',stock,'-I',(stock/'src').resolve(),
                '-I',HERE,'-I',link,HERE/'oracle.c']
    subprocess.run([*cmd,link/'libvive_dsd.a'],cwd=stock,check=True)
    subprocess.run([binary],check=True)


def public(stock,checked,scratch):
    for name,tree in [('stock',stock),('checked',checked)]:
        exe=scratch/(name+'-packets')
        cmd=client_link(tree)
        i=cmd.index('ffprobe_g')
        cmd[i:i+1]=[exe,'-std=c17','-I',tree,'-I',(tree/'src').resolve(),HERE/'packets.c']
        subprocess.run(cmd,cwd=tree,check=True)
        with (scratch/(name+'.trace')).open('wb') as stream:
            subprocess.run([exe,scratch/(name+'.pcm')],stdout=stream,check=True)
    for extension in ('pcm','trace'):
        assert (scratch/('stock.'+extension)).read_bytes()==(scratch/('checked.'+extension)).read_bytes(), extension


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for n in ['stock','checked','link','samples','out']:
        cli.add_argument('--'+n,type=Path,required=True)
    a=cli.parse_args()
    oracle(a.stock.resolve(),a.link.resolve(),a.out.resolve())
    public(a.stock.resolve(),a.checked.resolve(),a.out.resolve())
    sample=a.samples/'dst/dst-64fs44-2ch.dff'
    for fmt in ('s16le','f32le'):
        args=['-nostdin','-v','error','-i',sample,'-f',fmt,'pipe:1']
        pcm=[subprocess.run([build/'ffmpeg',*args],check=True,capture_output=True).stdout for build in [a.stock,a.checked]]
        assert pcm[0]==pcm[1] and pcm[0],fmt
        print(fmt,len(pcm[0]))
