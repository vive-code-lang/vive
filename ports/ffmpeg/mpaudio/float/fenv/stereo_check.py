"""Compare registered Layer III stereo and antialias output bits and sticky flags with FFmpeg."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FLOAT = HERE.parent
CORE = FLOAT.parents[3] / 'core'
sys.path.insert(0, str(CORE.parent))
from ports.ffmpeg.mpaudio.float.fenv.stereo_order import install_stereo_order
FLAGS = ['-std=c11', '-O3', '-fPIC', '-fno-fast-math', '-frounding-math', '-ffp-contract=off']


def recipe(stock, target, changed):
    text = subprocess.check_output(['make', '-snW', str(changed), 'V=1', target], cwd=stock, text=True)
    return next(shlex.split(line) for line in text.splitlines() if ' -o ' + target + ' ' in line)


def build_reference(stock, work):
    source = (stock / 'src').resolve()
    config = (stock / 'ffbuild/config.mak').read_text().splitlines()
    source_dir = next(line.split('=', 1)[1] for line in config if line.startswith('SRC_PATH='))
    unit = 'libavcodec/mpegaudiodec_float.c'
    cmd = recipe(stock, 'libavcodec/mpegaudiodec_float.o', Path(source_dir) / unit)
    original = work / 'original.o'
    cmd[cmd.index(next(arg for arg in cmd if arg.endswith(unit)))] = str(HERE / 'stereo.c')
    cmd[cmd.index('-o') + 1] = str(original)
    if '-MF' in cmd:
        cmd[cmd.index('-MF') + 1] = str(work / 'original.d')
    install_stereo_order(work, cmd[0], source)
    cmd[1:1] = ['-DMPA_STEREO_REFERENCE', '-I' + str(source / 'libavcodec'), '-I' + str(work)]
    subprocess.run(cmd, cwd=stock, check=True)
    return cmd[0], original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True, help='the configured, unmodified FFmpeg build')
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--pair', choices=('fused', 'split', 'add_split'), required=True,
                        help='antialias arithmetic order used by the FFmpeg build')
    parser.add_argument('--runtime', type=Path, default=CORE / 'runtime')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--native', type=Path, default=CORE / '.lake/build/bin/nativeC')
    source.add_argument('--emitted', type=Path, help='exports from a previous run, named after each Surface entry')
    args = parser.parse_args()
    stock, work = args.stock.resolve(), args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    cc, original = build_reference(stock, work)
    objects = [original]
    for program, entry, symbol in [
        (FLOAT.parent / 'stereo.vive', 'mp3_stereo_registered', 'vive_mp3_stereo_host'),
        (FLOAT / 'antialias.vive', 'mp3_antialias_' + args.pair, 'vive_mp3_antialias_host'),
    ]:
        emitted = (args.emitted or work) / (entry + '.c')
        if args.emitted is None:
            grants = [FLOAT / 'host_arithmetic.vive', CORE / 'std/ambient_f32.vive']
            if program.name == 'stereo.vive':
                grants.append(program)
            with emitted.open('wb') as dest:
                subprocess.run([args.native, 'export', program, entry, symbol,
                                '--use-module', FLOAT / 'arithmetic.vive', FLOAT / 'host_arithmetic.vive',
                                *[arg for module in grants for arg in ('--trust-foreign-module', module)]],
                               stdout=dest, check=True)
        obj = work / (entry + '.o')
        subprocess.run([cc, *FLAGS, '-I', args.runtime, '-c', emitted, '-o', obj], check=True)
        objects.append(obj)
    probe = work / 'probe.o'
    subprocess.run([cc, *FLAGS, '-c', HERE / 'stereo.c', '-o', probe], check=True)
    link = [arg for arg in recipe(stock, 'ffmpeg_g', 'libavcodec/libavcodec.a') if not arg.startswith('fftools/')]
    exe = work / 'compare'
    link[link.index('-o') + 1] = str(exe)
    link[1:1] = [*map(str, objects), str(probe)]
    subprocess.run(link, cwd=stock, check=True)
    subprocess.run([exe], check=True)


if __name__ == '__main__':
    main()
