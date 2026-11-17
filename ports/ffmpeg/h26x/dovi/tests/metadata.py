"""Compare captured metadata bytes, allocation failures and reference lifetimes to stock FFmpeg."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def check(stock, link, cc):
    here = Path(__file__).resolve().parent
    source = stock / 'src'
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for name, file, start, end in (
            ('context', 'dovi_rpu.c', 'void ff_dovi_ctx_unref(', 'const AVDOVIColorMetadata ff_dovi_color_default'),
            ('metadata', 'dovi_rpudec.c', 'int ff_dovi_get_metadata(', 'static inline uint64_t get_ue_coef('),
        ):
            text = (source / 'libavcodec' / file).read_text()
            (work / f'stock_{name}.inc').write_text(text[text.index(start):text.index(end)])
        results = []
        for checked in (False, True):
            exe = work / ('candidate' if checked else 'stock')
            subprocess.run([cc, '-std=c17', '-O2', f'-DCHECKED={int(checked)}',
                            '-I', work, '-I', link, '-I', stock, '-I', source,
                            here / 'metadata_client.c', *([link / 'libvive_dovi.a'] if checked else []),
                            stock / 'libavutil/libavutil.a', '-lm', '-pthread', '-o', exe], check=True)
            results.append(subprocess.run([exe], check=True, stdout=subprocess.PIPE).stdout)
        if results[0] != results[1]:
            raise SystemExit('Dolby Vision metadata or reference-lifetime observations differ')
        print(f'192 metadata histories, 288 profiles and reference replacement/flush matched '
              f'({len(results[0])} observed bytes).')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path, help='configured FFmpeg 8.1.1 stock build')
    parser.add_argument('link', type=Path, help='directory containing the checked libvive_dovi.a and headers')
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
