"""Compare every selected MPEG DCT32 with the original FFmpeg callback."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--runtime', type=Path, required=True)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--native-c', type=Path)
    source.add_argument('--emitted', type=Path, help='C exported on the developer host')
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    work, stock = args.work.resolve(), args.stock.resolve()
    work.mkdir(parents=True, exist_ok=True)
    generated = args.emitted
    if args.native_c:
        generated = work / 'dct32.c'
        with generated.open('wb') as output:
            subprocess.run([args.native_c, 'export', HERE / 'dct32.vive', 'mp3_dct32_float',
                            'vive_mp3_dct32_float'], stdout=output, check=True)
    libraries = ['avcodec', 'avutil']
    flags = dict(line.split('=', 1) for line in (stock / 'ffbuild/config.mak').read_text().splitlines()
                 if line.startswith('EXTRALIBS-'))
    extra = [flag for lib in libraries for flag in shlex.split(flags['EXTRALIBS-' + lib])]
    sanitizer = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if args.sanitize else []
    exe = work / 'dct32-check'
    subprocess.run([args.cc, '-std=c11', '-O2', '-fno-fast-math', '-frounding-math', '-ffp-contract=off',
                    *sanitizer, '-I', args.runtime, '-I', stock, '-I', (stock/'src').resolve(),
                    HERE/'check.c', generated, *[stock/f'lib{lib}/lib{lib}.a' for lib in libraries],
                    *extra, '-o', exe], check=True)
    subprocess.run([exe], check=True)


if __name__ == '__main__':
    main()
