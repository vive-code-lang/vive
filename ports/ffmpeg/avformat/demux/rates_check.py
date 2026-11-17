"""Compare FFmpeg's rate estimator at every packet in the host's four rounding modes."""
import argparse
from collections import Counter
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fields_check import compile_probe


def rates_adapter(source):
    first = source.index('static int get_std_framerate(')
    following = source.index('static int extract_extradata_check(', first)
    return source[:first] + '#include "rates_host.h"\n\n' + source[following:]


def check(stock, archives, out, media):
    paths = []
    for name, libs in [('stock', ()), ('surface', archives)]:
        exe = compile_probe(stock, out / name, libs, adapt=rates_adapter, test_source='rates_probe.c')
        path = exe.parent / 'rates.trace'
        with path.open('wb') as fp:
            subprocess.run([exe], stdout=fp, check=True)
        paths.append(path)
    if media:
        results = [subprocess.check_output([path.parent / 'probe', *media]) for path in paths]
        if results[0] != results[1]:
            raise ValueError(f'public stream rates differ: {results[0]!r}, {results[1]!r}')
        print(f'{len(results[0].splitlines())} public stream rate records in {len(media)} inputs')
    counts = Counter()
    with paths[0].open('rb') as old, paths[1].open('rb') as new:
        while True:
            a, b = old.read(20), new.read(20)
            if a != b:
                raise ValueError(f'record headers differ at byte {old.tell()-20}: {a!r}, {b!r}')
            if not a:
                break
            kind, mode, case, step, length = struct.unpack('=5I', a)
            a, b = old.read(length), new.read(length)
            if a != b:
                at = next(i for i, (x, y) in enumerate(zip(a,b)) if x != y) // 8 * 8
                x, y = [z[at:at+8].hex() for z in (a,b)]
                raise ValueError(f'type {kind}, mode {mode}, case {case}, frame {step}, slot {at//8}: {x} vs {y}')
            counts[kind] += 1
    print(f'{counts[1]} standard-rate tables, {counts[2]} time bases, {counts[3]} stream states, '
          f'{counts[4]} complete 399-rate error grids, {counts[6]+counts[7]} diagnostic events; four rounding modes')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--archive', type=Path, action='append', required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('media', type=Path, nargs='*')
    a = p.parse_args(); check(a.stock.resolve(), [x.resolve() for x in a.archive], a.out.resolve(), [x.resolve() for x in a.media])
