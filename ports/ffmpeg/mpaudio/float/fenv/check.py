"""Compare MPEG DCT and synthesis window samples and FP exception flags with FFmpeg."""
import argparse
from pathlib import Path
import platform
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FLOAT = HERE.parent
CORE = FLOAT.parents[3] / 'core'
sys.path.insert(0, str(CORE.parent))
from ports.ffmpeg.mpaudio.synth_dsp.scalar_order import scalar_dct_order
from ports.ffmpeg.mpaudio.float.build import install_window_order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True, help='configured stock FFmpeg build')
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--native', type=Path, default=CORE / '.lake/build/bin/nativeC')
    parser.add_argument('--runtime', type=Path, default=CORE / 'runtime')
    parser.add_argument('--emitted', type=Path, help='previously exported workers for a cross-host check')
    args = parser.parse_args()
    stock, work = args.stock.resolve(), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = (stock / 'src').resolve()
    recipe = subprocess.check_output(['make', '-snW', 'libavcodec/libavcodec.a', 'V=1', 'ffmpeg_g'],
                                     cwd=stock, text=True)
    link = next(shlex.split(line) for line in recipe.splitlines() if ' -o ffmpeg_g ' in line)
    link = [arg for arg in link if not arg.startswith('fftools/')]
    cc = link[0]
    order = scalar_dct_order(cc, source)
    (work / 'vive_mpa_scalar_order.h').write_text(f'#define VIVE_MPA_SCALAR_DCT_PROFILE {order}\n')
    install_window_order(work, cc, source)
    objects = []
    flags = [cc, '-std=c11', '-O3', '-fno-fast-math', '-frounding-math', '-ffp-contract=off']
    for worker, entry, symbol in [('dct32/dct32.vive', 'mp3_dct32_float', 'vive_mp3_dct32_host'),
                                  ('window.vive', 'mp3_float_window', 'vive_mp3_float_window_host')]:
        emitted = (args.emitted or work) / (symbol + '.c')
        if args.emitted is None:
            with emitted.open('wb') as output:
                subprocess.run([args.native, 'export', FLOAT / worker, entry, symbol,
                                '--use-module', FLOAT / 'arithmetic.vive', FLOAT / 'host_arithmetic.vive',
                                '--trust-foreign-module', FLOAT / 'host_arithmetic.vive',
                                '--trust-foreign-module', CORE / 'std/ambient_f32.vive'], stdout=output, check=True)
        obj = work / (symbol + '.o')
        subprocess.run([*flags, '-I', args.runtime, '-c', emitted, '-o', obj], check=True)
        objects.append(obj)
    probe = work / 'synthesis.o'
    subprocess.run([*flags, '-I', stock, '-I', source, '-I', FLOAT / 'dct32', '-I', work,
                    '-c', HERE / 'synthesis.c', '-o', probe], check=True)
    objects.append(probe)
    exe = work / 'synthesis'
    link[link.index('-o') + 1] = str(exe)
    link[1:1] = map(str, objects)
    subprocess.run(link, cwd=stock, check=True)
    if platform.machine() != 'x86_64':
        subprocess.run([exe], check=True)
        return
    from ports.ffmpeg.mpaudio.synth_dsp.padding_control import padding_object
    print('Raw x86 SSE stack padding', flush=True)
    subprocess.run([exe, '--raw-sse-padding'], check=True)
    control = work / 'initialized-synthesis'
    link[link.index('-o') + 1] = str(control)
    link.insert(1, str(padding_object(stock, work)))
    subprocess.run(link, cwd=stock, check=True)
    print('Initialized x86 SSE stack padding', flush=True)
    subprocess.run([control], check=True)


if __name__ == '__main__':
    main()
