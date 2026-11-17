"""Compare RK Audio probability updates, decoded errors and real output against FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0,str(PORT))
from native_exports import export_sources
from upstream.avclient import client_link


def oracle(stock, scratch, compiler, cc):
    scratch.mkdir(parents=True, exist_ok=True)
    roots = {'range': ('rka_range_start','rka_range_bool','rka_frequency','rka_range_update'),
             'adaptive': ('rka_adaptive_init','rka_adaptive'), 'models': ('rka_magnitude',)}
    obj = []
    for unit, names in roots.items():
        for c in export_sources(compiler,scratch,[(HERE/(unit+'.vive'),names)]):
            o = c.with_suffix('.o')
            subprocess.run([cc,'-O2','-std=c11','-I',str(PORT.parents[1]/'core/runtime'),'-c',c,'-o',o],check=True)
            obj.append(o)
    cmd = client_link(stock)
    i = cmd.index('ffprobe_g')
    exe = scratch/'original-vs-checked'
    cmd[i:i+1] = [exe,'-std=c17','-Wno-pointer-sign','-I',stock,'-I',(stock/'src').resolve(),
                   '-I',HERE,HERE/'oracle.c',*obj]
    subprocess.run(cmd,cwd=stock,check=True)
    subprocess.run([exe],check=True)


def public(stock, checked, media, scratch):
    for name, source in [('packets',HERE/'packets.c'),('index',HERE.parent/'format/index.c')]:
        for role, tree in [('stock',stock),('checked',checked)]:
            exe = scratch / (name+'-'+role)
            cmd = client_link(tree)
            i = cmd.index('ffprobe_g')
            cmd[i:i+1] = [exe,'-std=c17','-I',tree,'-I',(tree/'src').resolve(),source]
            subprocess.run(cmd,cwd=tree,check=True)
            if name == 'packets':
                subprocess.run([exe,media,scratch/(role+'.pcm'),scratch/(role+'.trace')],check=True)
            else:
                with (scratch/(role+'.index')).open('wb') as sink:
                    subprocess.run([exe,media],stdout=sink,check=True)
        for suffix in (('pcm','trace') if name=='packets' else ('index',)):
            assert (scratch/('stock.'+suffix)).read_bytes() == (scratch/('checked.'+suffix)).read_bytes(), suffix


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('stock','checked','samples','out'):
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--compiler',type=Path,default=PORT.parents[1]/'core/.lake/build/bin/nativeC')
    parser.add_argument('--cc',default='clang')
    a=parser.parse_args()
    oracle(a.stock.resolve(),a.out.resolve(),a.compiler.resolve(),a.cc)
    media=a.samples/'lossless-audio/luckynight-partial.rka'
    public(a.stock.resolve(),a.checked.resolve(),media.resolve(),a.out.resolve())
    for fmt in ['s16le','framecrc']:
        argv=['-nostdin','-v','error','-i',media,'-f',fmt,'pipe:1']
        outputs=[subprocess.run([exe/'ffmpeg',*argv],capture_output=True,check=True).stdout for exe in [a.stock,a.checked]]
        assert outputs[0]==outputs[1] and outputs[0]
        print(fmt,len(outputs[0]))
