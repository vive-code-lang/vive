"""Compare every registered float DSP callback with the configured FFmpeg library."""
import argparse
from itertools import zip_longest
import os
from pathlib import Path
import shlex
from shutil import copyfile
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.float_dsp.build import library


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', required=True, type=Path, help='configured stock FFmpeg build')
    parser.add_argument('--source', type=Path, help='defaults to BUILD/src')
    parser.add_argument('--core', type=Path, default=HERE.parents[3] / 'core')
    parser.add_argument('--native', type=Path)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--target-exec', default=os.environ.get('TARGET_EXEC', ''),
                        help='target runner and arguments, such as qemu-riscv32 -L SYSROOT')
    args = parser.parse_args()
    build = args.build.resolve()
    source = (args.source or build / 'src').resolve()
    compiler = args.native or args.core / '.lake/build/bin/nativeC'
    config = (build / 'ffbuild/config.mak').read_text().splitlines()
    libs = shlex.split(next(s.partition('=')[2] for s in config if s.startswith('EXTRALIBS-avutil=')))
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        archive = library(work, compiler, args.cc, args.core / 'runtime')
        (work / 'libavutil').mkdir()
        names = ('float_dsp', 'float_scalarproduct')
        for name in names:
            copyfile(source / f'libavutil/{name}.c', work / f'libavutil/{name}.c')
        patch = (HERE / 'ffmpeg.patch').read_text()
        subprocess.run(['patch', '-s', '-p1'], cwd=work, input=patch[patch.index('--- a/libavutil/'):],
                       text=True, check=True)
        cc = [args.cc, '-std=c11', '-O2', '-I', work, '-I', build, '-I', source, '-I', source / 'libavutil']
        objects = []
        for name in names:
            obj = work / f'{name}.o'
            subprocess.run([*cc, '-DCONFIG_LIBVIVE_FLOAT_DSP=1', '-c', work / f'libavutil/{name}.c',
                            '-o', obj], check=True)
            objects.append(obj)
        stock = build / 'libavutil/libavutil.a'
        for name, members in [('stock', [stock]), ('surface', [*objects, stock, archive])]:
            exe = work / name
            subprocess.run([*cc, HERE / 'check.c', *members, *libs, '-o', exe], check=True)
            with (work / f'{name}.txt').open('wb') as out:
                subprocess.run([*shlex.split(args.target_exec), exe], stdout=out, check=True)
        with (work / 'stock.txt').open() as left, (work / 'surface.txt').open() as right:
            count = 0
            for count, (expected, observed) in enumerate(zip_longest(left, right), 1):
                if expected == observed:
                    continue
                if expected is None or observed is None:
                    raise ValueError(f'different numbers of observations at row {count}')
                a, b = expected.split(), observed.split()
                where = ' '.join(a[:6])
                if a[6] != b[6]:
                    raise ValueError(f'{where}: exception flags {a[6]} stock, {b[6]} Surface')
                lane = next(i for i in range(7, len(a)) if a[i] != b[i])
                raise ValueError(f'{where}: lane {lane - 7}, {a[lane]} stock, {b[lane]} Surface')
        print(f'{count} floating DSP results matched bit-for-bit, including exception flags')


if __name__ == '__main__':
    main()
