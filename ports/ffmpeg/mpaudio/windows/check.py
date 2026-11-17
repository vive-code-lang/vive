"""Check each native window word and rounding mode against pinned FFmpeg."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command
from ports.ffmpeg.mpaudio.windows.build import objects


def grade(args):
    build, work = args.stock.resolve(), args.work.resolve()
    src = (build/'src').resolve()
    work.mkdir(exist_ok=True, parents=True)
    sanitizer = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if args.sanitize else []
    units = objects(work, args.native, args.cc, args.runtime, emitted=args.emitted, flags=sanitizer)
    if '#define ARCH_X86 1' in (build/'config.h').read_text():
        source = 'libavcodec/x86/mpegaudiodsp.c'
        observed, obj = work/'private_window.c', work/'private_window.o'
        observed.write_text('#include "'+str(src/source)+'"\nconst float *read_native_packed(void);\n'
                            'const float *read_native_packed(void) { return &mdct_win_sse[0][0][0]; }\n')
        cmd, orig = compile_command(build, source)
        cmd[cmd.index(orig)], cmd[cmd.index('-o')+1] = observed, obj
        if '-MF' in cmd:
            cmd[cmd.index('-MF')+1] = work/'private_window.d'
        subprocess.run(cmd, cwd=build, check=True)
        units.append(obj)
    config = dict(line.split('=',1) for line in (build/'ffbuild/config.mak').read_text().splitlines()
                  if line.startswith('EXTRALIBS-'))
    libs = [build/f'lib{n}/lib{n}.a' for n in ('avcodec', 'avutil')]
    flags = [v for n in ('avcodec', 'avutil') for v in shlex.split(config['EXTRALIBS-'+n])]
    exe = work/'probe'
    subprocess.run([args.cc, *sanitizer, '-std=c11', '-O2', '-frounding-math', '-I', build, '-I', src,
                    HERE/'probe.c', *units, *libs, *flags, '-o', exe], check=True)
    for mode in range(4):
        subprocess.run([exe, str(mode)], check=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--emitted', type=Path)
    p.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    p.add_argument('--runtime', type=Path, default=ROOT/'core/runtime')
    p.add_argument('--native', type=Path, default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--sanitize', action='store_true')
    grade(p.parse_args())
