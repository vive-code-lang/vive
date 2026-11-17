"""Compare checked SBR reconstructions with the private workers in the pinned decoder."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def worker(text, signature):
    start = text.index(signature)
    return text[start:text.index('\n}', start) + 2]


def check(stock, checked, cc, link):
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for unit, kind in (('aacsbr', 'float'), ('aacsbr_fixed', 'fixed')):
            imports = subprocess.check_output(['nm', '-u', checked / 'libavcodec' / (unit + '.o')], text=True).split()
            exposed = {name.lstrip('_') for name in imports}
            expected = {'vive_aac_sbr_chirp', 'vive_aac_sbr_dequant_plane', 'vive_aac_sbr_dequant_' + kind, 'vive_aac_sbr_inverse_' + kind}
            if expected - exposed:
                raise ValueError(f'{unit} does not call {sorted(expected - exposed)}')
            original = (stock / 'src/libavcodec' / (unit + '.c')).read_text()
            header = original[original.index('#define USE_FIXED'):original.index('static ', original.index('#include <math.h>'))]
            if unit == 'aacsbr':
                header += worker(original, 'static av_always_inline float exp2fi(')
            for name in ('dequant', 'chirp', 'hf_inverse_filter'):
                header += '\n' + worker(original, 'static void sbr_' + name + '(').replace('sbr_' + name + '(', 'reference_' + name + '(', 1)
            (tmp / 'pinned_sbr.h').write_text(header + '\n')
            subprocess.run([cc, '-std=c11', '-O2', '-DHAVE_AV_CONFIG_H', '-I', tmp, '-I', checked,
                            '-I', stock / 'src', '-I', stock / 'src/libavcodec', '-I', link,
                            Path(__file__).with_name('reconstruction.c'), link / 'libvive_aac_sbr.a',
                            stock / 'libavutil/libavutil.a', '-lm', '-pthread', '-o', tmp / 'compare'], check=True)
            subprocess.run([tmp / 'compare'], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('stock', 'checked', 'link'):
        parser.add_argument(arg, type=Path)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.cc, args.link.resolve())
