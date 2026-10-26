"""Check equivalent clamped endpoint expressions and guards that fail to order their inputs."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import tempfile

from check import MAX, check_programs, weave_into

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]

GUARDS = {
    'lt': ('lt first n -> cuts empty', lambda first, n: first < n),
    'le': ('le first n -> cuts empty', lambda first, n: first <= n),
    'not-gt': ('lt n first -> empty cuts', lambda first, n: first <= n),
    'not-ge': ('le n first -> empty cuts', lambda first, n: first < n),
    'wrong': ('lt n first -> cuts empty', lambda first, n: first > n),
    'joined': ('lt first n -> cuts cuts', lambda first, n: True),
}


@dataclass(frozen=True)
class Form:
    guard: str = 'lt'
    test: str = 'lt'
    flip_min: bool = False
    flip_add: bool = False
    widths: tuple = (None, None)
    maximum: bool = False
    refuse_empty: bool = False


FORMS = {
    'commuted-add': Form(flip_add=True),
    'commuted-min': Form(flip_min=True),
    'inclusive': Form(guard='le', test='le'),
    'inverse': Form(guard='not-gt', test='le', flip_min=True, flip_add=True),
    'inverse-strict': Form(guard='not-ge', flip_add=True),
    'empty-refusal': Form(guard='not-gt', test='le', flip_add=True, refuse_empty=True),
    'literals': Form(guard='not-gt', test='le', flip_min=True, widths=(3, MAX)),
    'mixed-width': Form(guard='le', flip_add=True, widths=(None, 0)),
    'wrong-edge': Form(guard='wrong', test='le', flip_min=True),
    'same-target': Form(guard='joined', flip_add=True),
    'maximum': Form(guard='le', test='le', maximum=True),
}


def program(form):
    src = (HERE / 'weave.vive').read_text().replace(GUARDS['lt'][0], GUARDS[form.guard][0])
    for (limit, begin, name), width in zip((('middle', 'first', 'left_width'), ('stop', 'middle', 'right_width')),
                                         form.widths):
        operand = name if width is None else str(width)
        a, b = ('room', operand) if form.flip_min else (operand, 'room')
        yes, no = (b, a) if form.maximum else (a, b)
        src = src.replace(f'select.lt {limit} {name} room {name} room', f'select.{form.test} {limit} {a} {b} {yes} {no}')
        if form.flip_add:
            src = src.replace(f'add {limit} {begin} {limit}', f'add {limit} {limit} {begin}')
    if form.refuse_empty:
        src = src.replace('done:\n  return ok', 'done:\n  eq first stop -> refused completed\ncompleted:\n  return ok', 1)
    return src


def oracle(label, n, first, left, right, capacity):
    form = FORMS[label]
    dst = [0] * n
    mid, ok = first, True
    if GUARDS[form.guard][1](first, n):
        w, u = (arg if fixed is None else fixed for arg, fixed in zip((left, right), form.widths))
        choose = max if form.maximum else min
        mid = (first + choose(w, (n - first) & MAX)) & MAX
        stop = (mid + choose(u, (n - mid) & MAX)) & MAX
        ok = weave_into(range(17, n + 17), dst, first, mid, stop)
        if form.refuse_empty and first == stop:
            ok = False
    value = (33 * int(ok) + mid) & MAX
    for cell in dst:
        value = (33 * value + cell) & MAX
    return value


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler', type=Path, default=CORE / '.lake/build/bin/nativeC')
    p.add_argument('--emit', choices=FORMS, help='write a selected fixture to standard output')
    args = p.parse_args()
    if args.emit:
        print(program(FORMS[args.emit]), end='')
    else:
        with tempfile.TemporaryDirectory() as temp:
            counts = check_programs(args.compiler.resolve(), Path(temp), ((k, program(v)) for k, v in FORMS.items()), oracle)
        print(f'{counts[0]} native and {counts[1]} reference calls agree with the unsigned endpoint model')
