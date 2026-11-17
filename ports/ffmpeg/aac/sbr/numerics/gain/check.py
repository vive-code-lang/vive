"""Compare both registered SBR gain calculators with their original n8.1.1 arithmetic."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from upstream.avcodec_client import compile_client


def check(stock, checked, link, cc):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for kind, unit in [('float', 'aacsbr'), ('fixed', 'aacsbr_fixed')]:
            symbol = 'vive_aac_sbr_gain_' + kind
            imports = subprocess.check_output(['nm', '-u', checked / 'libavcodec' / (unit + '.o')], text=True)
            if symbol not in {s.lstrip('_') for s in imports.split()}:
                raise ValueError(f'{unit} does not call {symbol}')
            source = (stock / 'src/libavcodec' / (unit + '.c')).read_text()
            begin = source.index('static void sbr_gain_calc(')
            end = source.index('\n}', begin) + 2
            (work / 'pinned_gain.h').write_text(source[begin:end].replace('sbr_gain_calc(', 'upstream_gain(', 1))
            flags = ['-DUSE_FIXED=' + str(int(kind == 'fixed')), '-I' + str(link), '-I' + str(work),
                     '-O3', '-fno-math-errno', '-fno-signed-zeros']
            driver = compile_client(checked, HERE / 'client.c', work / ('gain-' + kind), cc=cc, flags=flags)
            subprocess.run([driver], check=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ('stock', 'checked', 'link'):
        ap.add_argument(name, type=Path)
    ap.add_argument('--cc')
    a = ap.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.link.resolve(), a.cc)
