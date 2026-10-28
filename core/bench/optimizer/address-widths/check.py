"""Compare real C address operations and the checked Lean models with integer intervals."""
import argparse
import itertools
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def ranges(top):
    mid = top // 2 + 1
    positions = (0, 1, 7, 8, 9, mid - 1, mid, mid + 1, top - 8, top - 7, top - 1, top)
    sizes = (0, 1, 2, 7, 8, 9, top // 8, top // 8 + 1, mid - 1, mid, top - 1, top)
    return list(itertools.product(positions, sizes))


def interval(base, size, top):
    if not size:
        return True, top, 0
    return base != 0 and base + size <= top + 1, base, (base + size - 1) % (top + 1)


def check(width, native, lean):
    top = (1 << width) - 1
    cases = list(itertools.product(ranges(top), repeat=2))
    lines = [f'{p} {n} {q} {m}' for (p, n), (q, m) in cases]
    source = '\n'.join(lines) + '\n'
    physical = subprocess.check_output([native], input=source, text=True).splitlines()
    bits, alignment = map(int, physical.pop(0).split())
    assert bits == width, 'C executable has the wrong address width'
    with tempfile.TemporaryDirectory() as tmp:
        inputs = Path(tmp) / 'ranges.txt'
        inputs.write_text(source)
        model = subprocess.check_output([*lean, '--run', HERE / 'evaluate.lean', str(width), str(alignment), inputs],
                                       cwd=CORE, text=True).splitlines()
    assert len(physical) == len(model) == len(cases)
    opened = intersected = 0
    for ((p, n), (q, m)), c, formal in zip(cases, physical, model):
        a, alo, ahi = interval(p, n, top)
        b, blo, bhi = interval(q, m, top)
        overlap = a and b and n != 0 and m != 0 and max(p, q) < min(p + n, q + m)
        valid_word = n <= top // 8 and (not n or p % alignment == 0)
        expected = f'{int(a)} {int(b)} {alo} {ahi} {blo} {bhi} {int(overlap)} {int(valid_word)} {n * 8 if valid_word else 0}'
        assert c == formal == expected, ((p, n, q, m), c, formal, expected)
        opened += a and b
        intersected += overlap
    print(f'{width}-bit, word alignment {alignment}: {len(cases)} pairs, {opened} jointly open, {intersected} overlap')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width', type=int, choices=[32, 64])
    parser.add_argument('native', type=Path, help='compiled native.c for this width')
    parser.add_argument('--lean', type=Path, help='Lean binary with the Core library on LEAN_PATH')
    args = parser.parse_args()
    check(args.width, args.native.resolve(), [args.lean] if args.lean else ['lake', 'env', 'lean'])
