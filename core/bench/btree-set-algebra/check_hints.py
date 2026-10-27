"""Check lazy set iterator bounds against stock Rust and the true suffix length."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

from check import CORE, HERE, MAX, NATIVE, outputs


def cases():
    layouts = [
        (0, 0, 0, 0, 1, 1), (0, 13, 0, 1, 1, 2), (17, 0, 2, 1, 2, 1),
        (1, 1, 7, 7, 1, 1), (19, 19, 0, 0, 1, 1), (21, 19, 0, 1, 2, 2),
        (21, 19, 0, 40, 2, 2), (21, 19, 36, 0, 2, 2), (23, 19, 0, 44, 2, 1),
        (37, 11, 1, 2, 2, 3), (65, 3, MAX - 9, MAX - 2, 1, 2), (257, 131, 5, 2, 1, 3),
        *((n, 2, 0, 9, 1, 9) for n in (31, 32, 33)),
        *((2, n, 9, 0, 9, 1) for n in (31, 32, 33)),
    ]
    for layout, op, flags, cut in product(layouts, range(4), (0, 3, 4, 8, 11, 12), (0, 1, 2, 5, 16, 63, 521)):
        yield (*layout, op, flags, cut)

    # Every pair of subsets of four ordered keys, at every prefix including exhaustion.
    for left, right, op, flags, cut in product(range(16), range(16), range(4), (16, 27), range(6)):
        yield (4, 4, 0, 0, left, right, op, flags, cut)


def members(n, base, stride, flags):
    if flags & 16:
        return {base + i for i in range(n) if stride & (1 << i)}
    return {(base + i * stride) & MAX for i in range(n)}


def check(tmp, sanitize):
    source = HERE / 'hints.vive'
    (tmp / 'unit.c').write_bytes(sp.check_output([NATIVE, 'export', source, 'hint_probe', 'vive_range']))
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if sanitize else []
    native = tmp / 'hints'
    sp.run([os.getenv('CC', 'cc'), '-O2', '-std=c11', *flags, '-I', tmp, '-I', CORE/'runtime',
            HERE.parent/'btree-bounds/range_host.c', '-o', native], check=True)
    rust = tmp / 'stock'
    sp.run([os.getenv('RUSTC', 'rustc'), '--edition=2024', '-O', HERE/'hints.rs', '-o', rust], check=True)

    fixtures = list(cases())
    observed = outputs(native, ((*c, -1) for c in fixtures))
    stock = outputs(rust, fixtures)
    refs = 0
    for i, (case, got, oracle) in enumerate(zip(fixtures, observed, stock, strict=True)):
        status, value = got.split()
        assert status == '1' and value == oracle, (case, got, oracle)
        n, m, a, b, s, t, op, flags, prefix = case
        left = members(n, a, s, flags)
        right = left if flags & 4 else members(m, b, t, flags)
        suffix = max(0, len((left | right, left & right, left - right, left ^ right)[op]) - prefix)
        word = int(value)
        lower, upper, count = word >> 42, (word >> 21) & 0x1fffff, word & 0x1fffff
        assert lower <= count <= upper and count == suffix, (case, lower, upper, count, suffix)
        if i % 547 == 0:
            ref = json.loads(sp.check_output([NATIVE, 'reference', source, 'hint_probe',
                                              *map(str, case), '--fuel', '12000000']))
            assert ref == dict(status='ok', result=word)
            refs += 1
    print(f'{len(fixtures)} size-hint histories matched Rust and the true suffix, {refs} Reference')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    with tempfile.TemporaryDirectory() as d:
        check(Path(d), parser.parse_args().sanitize)
