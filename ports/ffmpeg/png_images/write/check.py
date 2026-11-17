"""Compare delayed encoder packets, metadata, option errors and native allocator failure."""
import argparse
import json
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def observer(build, link, output):
    config = dict(line.split('=', 1) for line in (build/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    libraries = ('avcodec', 'swresample', 'avutil')
    command = [config['CC'], '-O2', '-I', build, '-I', build/'src', HERE/'controls.c',
               *shlex.split(config['LDFLAGS']), '-L', link, '-o', output]
    command.extend(build/f'lib{lib}/lib{lib}.a' for lib in libraries)
    for lib in libraries:
        command.extend(shlex.split(config['EXTRALIBS-' + lib]))
    subprocess.run(command, check=True)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('stock-build', 'checked-build', 'link', 'out'):
        parser.add_argument('--' + flag, type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    programs = [observer(build, args.link, args.out/('probe-' + mode))
                for mode, build in [('stock', args.stock_build), ('checked', args.checked_build)]]
    result = []
    for codec in ('png', 'apng'):
        for dpi, dpm, fail, count in [(0,0,0,3), (96,0,0,3), (0,3780,0,3), (96,3780,0,3),
                                      (0,0,0,0), (0,0,1,3), (0,0,2,3), (0,0,3,3)]:
            options = [codec, *map(str, (dpi, dpm, fail, count))]
            receipts = [subprocess.run([program, *options], capture_output=True, check=True).stdout for program in programs]
            if receipts[0] != receipts[1]:
                raise AssertionError(f'{options} produced different AVCodec results')
            if not fail and count and not (dpi and dpm) and b'packet ' not in receipts[0]:
                raise AssertionError(f'{options} did not emit a packet')
            result.append(options)
    (args.out/'result.json').write_text(json.dumps({'cases': len(result), 'options': result}, indent=2) + '\n')
    print(f'{len(result)} encoder API cases matched')


if __name__ == '__main__':
    main()
