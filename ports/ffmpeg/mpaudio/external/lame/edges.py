"""Compare FFmpeg's LAME failure states and float conversion after the public check."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.external.lame.build import ROOTS
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command
from ports.ffmpeg.upstream.native_probe import relink


def main(stock, work):
    relative = 'libavcodec/libmp3lame.c'
    original = stock/'src'/relative
    traces = []
    for mode, checked in [('stock',False),('checked',True)]:
        text = ((work/relative) if checked else original).read_text()
        first = text.index('} LAMEContext;') + len('} LAMEContext;')
        src, obj, exe = (work/(mode+'-edges'+s) for s in ('.c','.o',''))
        src.write_text(text[:first]+'\n#include "edge_alloc.h"\n'+text[first:]+'\n#include "edges.c"\n')
        command, input_ = compile_command(stock, relative)
        command[command.index(input_)], command[command.index('-o')+1] = src, obj
        if '-MF' in command: command[command.index('-MF')+1] = obj.with_suffix('.d')
        flags = ['-I', HERE, '-I', original.parent,'-I',work/'include',f'-DCONFIG_LIBVIVE_MPAUDIO={int(checked)}']
        subprocess.run([command[0], *flags, *command[1:]], cwd=stock, check=True)
        relink(stock, obj, exe, [work/(name+'.o') for name in ROOTS] if checked else (), probe=True)
        result = subprocess.run([exe], capture_output=True)
        (work/(mode+'-edges.log')).write_bytes(result.stdout)
        result.check_returncode()
        traces.append(result.stdout)
    assert traces[0]==traces[1], 'See stock-edges.log and checked-edges.log'
    print('3 allocation-failure cleanups, 7 buffered/error cases, 8 float/fenv vectors')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    main(a.stock.resolve(),a.out.resolve())
