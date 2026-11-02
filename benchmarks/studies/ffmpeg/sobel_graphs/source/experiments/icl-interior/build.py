"""Build the two private Sobel controls from the exact fixed FMA provider."""
import argparse
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]


def run(*args):
    subprocess.run([str(arg) for arg in args], check=True)


def build(provider, runtime, cc, out):
    out.mkdir(parents=True, exist_ok=True)
    source = (provider / 'sobel_icl_fma.c').read_text()
    helpers, export, _ = source.partition('\nbool vive_sobel_icl_fma(')
    if not export:
        raise ValueError('The provider must contain the fixed sobel_icl_fma export.')
    (out / 'original_icl_helpers.h').write_text(helpers + '\n')
    original = out / 'original-fixed.o'
    run('objcopy', '--redefine-sym', 'vive_sobel_icl_fma=vive_sobel_icl_fma_reference',
        provider / 'sobel_icl_fma.o', original)
    for name, flags in [('scalar', []), ('wide', ['-mavx512f', '-mavx512bw', '-DSOBEL_WIDE_CONTROL'])]:
        dest = out / name
        dest.mkdir(exist_ok=True)
        obj = dest / 'sobel_icl_fma.o'
        run(cc, '-std=c11', '-O3', '-fPIC', '-fno-math-errno', '-ffp-contract=off', '-mfma', *flags,
            '-I', out, '-I', runtime, '-include', PORT / 'vive_sobel.h', '-c', HERE / 'interior.c', '-o', obj)
        binary = dest / 'fp_rows'
        run(cc, '-std=c11', '-O2', '-ffp-contract=off', HERE / 'fp_rows.c', obj, original, '-lm', '-o', binary)
        run(binary)
        archive = dest / 'libvive_sobel.a'
        shutil.copyfile(provider / archive.name, archive)
        run('ar', 'd', archive, obj.name)
        run('ar', 'rcs', archive, obj, original)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--provider', type=Path, required=True)
    parser.add_argument('--runtime', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--cc', default='clang-18')
    args = parser.parse_args()
    build(args.provider.resolve(), args.runtime.resolve(), args.cc, args.out.resolve())
