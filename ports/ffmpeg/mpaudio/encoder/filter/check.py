"""Compare the checked MP2 filter with FFmpeg's encoder under its configured build flags."""
import argparse
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[4] / 'core'


def recipe(stock, target, changed):
    response = subprocess.check_output(['make', '-snW', str(changed), 'V=1', target],
                                       cwd=stock, text=True)
    return next(shlex.split(line) for line in response.splitlines() if ' -o ' + target + ' ' in line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', required=True, type=Path)
    parser.add_argument('--work', required=True, type=Path)
    parser.add_argument('--cc', help='use a different host C compiler')
    parser.add_argument('--runtime', type=Path, default=CORE / 'runtime')
    parser.add_argument('--sanitize', action='store_true')
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument('--native', type=Path, default=CORE / '.lake/build/bin/nativeC')
    choice.add_argument('--emitted', type=Path, help='Surface C exported on another host')
    args = parser.parse_args()
    stock, work = args.stock.resolve(), args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    source = (stock / 'src').resolve()
    src_path = next(line.split('=', 1)[1] for line in (stock / 'ffbuild/config.mak').read_text().splitlines()
                    if line.startswith('SRC_PATH='))
    original = 'libavcodec/mpegaudioenc.c'
    compile_cmd = recipe(stock, 'libavcodec/mpegaudioenc.o', Path(src_path) / original)
    cc = args.cc or compile_cmd[0]
    flags = ['-fsanitize=address,undefined', '-fno-omit-frame-pointer'] if args.sanitize else []
    emitted = args.emitted
    if emitted is None:
        emitted = work / 'filter.c'
        with emitted.open('wb') as dest:
            subprocess.run([args.native.resolve(), 'export', HERE / 'filter.vive',
                            'mp2_filter_channel', 'vive_mp2_filter_channel'], stdout=dest, check=True)
    candidate, baseline = work / 'filter.o', work / 'probe.o'
    subprocess.run([cc, '-std=c11', '-O2', *flags, '-I', args.runtime,
                    '-c', emitted, '-o', candidate], check=True)
    if args.cc:
        cpp = [arg for arg in compile_cmd if arg.startswith(('-D', '-U', '-I'))]
        compile_cmd = [cc, *cpp, '-std=c17', '-O2', '-c', '-o', str(baseline), original]
    compile_cmd[1:1] = [*flags, '-I' + str(source / 'libavcodec')]
    compile_cmd[compile_cmd.index(next(x for x in compile_cmd if x.endswith(original)))] = str(HERE / 'probe.c')
    compile_cmd[compile_cmd.index('-o') + 1] = str(baseline)
    if '-MF' in compile_cmd:
        compile_cmd[compile_cmd.index('-MF') + 1] = str(work / 'probe.d')
    subprocess.run(compile_cmd, cwd=stock, check=True)
    link = [arg for arg in recipe(stock, 'ffmpeg_g', 'libavcodec/libavcodec.a')
            if not arg.startswith('fftools/')]
    if args.cc:
        libs = [arg for i, arg in enumerate(link) if arg.startswith(('-L', '-l', '-Wl,'))
                or arg in ('-pthread', '-framework') or arg.endswith('.a') or link[i - 1] == '-framework']
        link = [cc, '-o', 'ffmpeg_g', *libs]
    exe = work / 'compare'
    link[link.index('-o') + 1] = str(exe)
    link[1:1] = [*flags, str(baseline), str(candidate)]
    subprocess.run(link, cwd=stock, check=True)
    subprocess.run([exe], check=True)


if __name__ == '__main__':
    main()
