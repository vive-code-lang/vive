#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Validate selected motion against checked paths and native boundary observations."""
import ctypes as c
import json
from pathlib import Path
import re
import sys
import tempfile

from check_experiments import CORE, command
from check_wide_arithmetic import Case, SENTINEL, build, reference, word_call

HERE = CORE / 'tests/integration/loop_plans'
DIVISION = HERE / 'motion-placement.vive'
WORD = c.c_uint64
MAX = (1 << 64) - 1

# bytes, start, x, y, mode, (outer status, retained cursor, published word),
# (scratch initializations, scratch advances) under the selected speed body.
ROWS = (
    ('', 255, 2, 1, 0, (1, 255, 19), (0, 0)),
    ('ff', 0, 2, 1, 1, (1, 0, 19), (0, 0)),
    ('', 0, 2, 1, 1, (0, 0, 19), (0, 0)),
    ('', 0, 2, 1, 0, (0, 0, 19), (1, 0)),
    ('fe', 0, 2, 1, 0, (0, 0, 25), (1, 0)),
    ('ff', 0, 2, 1, 0, (1, 255, 25), (1, 1)),
    ('01fe', 0, 2, 1, 0, (0, 1, 48), (1, 1)),
    ('02fffe', 0, 2, 1, 0, (0, 2, 48), (1, 1)),
    ('0102fe', 0, 2, 1, 1, (0, 2, 88), (1, 1)),
    ('01', 0, 2, 1, 1, (0, 1, 25), (1, 0)),
    ('010203fe', 0, 2, 1, 0, (0, 3, 145), (1, 3)),
    ('010203fe', 0, 2, 1, 1, (0, 3, 145), (1, 2)),
    ('01fe', 0, MAX - 1, MAX, 0, (0, 1, 32), (1, 1)),
)

WORKERS = ('chase', 'peeled')
EVENTS = ('init', 'advance')


def counter_name(worker, event):
    return f'vive_motion_{worker}_{event}'


def native_rows(binary, *, traced=False):
    fn = binary.vive_motion_check
    fn.argtypes = [c.c_void_p, c.c_size_t, WORD, WORD, WORD, WORD, *[c.POINTER(WORD)] * 3]
    fn.restype = c.c_bool
    if traced:
        counters = tuple(WORD.in_dll(binary, counter_name(worker, event)) for worker in WORKERS for event in EVENTS)
    for data, cursor, x, y, mode, want, counts in ROWS:
        raw = bytes.fromhex(data)
        backing = c.create_string_buffer(b'\xa5' + raw + b'\x5a', len(raw) + 2)
        before = backing.raw
        outputs = [WORD(SENTINEL) for _ in want]
        if traced:
            for counter in counters:
                counter.value = 0
        assert fn(c.byref(backing, 1), len(raw), cursor, x, y, mode, *(c.byref(o) for o in outputs))
        assert tuple(o.value for o in outputs) == want and backing.raw == before, (data, cursor, mode)
        if traced:
            expected = counts + (0, 0) if mode == 0 else (0, 0) + counts
            assert tuple(counter.value for counter in counters) == expected, (data, cursor, mode, expected)


def traced_copy(source, target, selected):
    text = source.read_text()
    starts = []
    for worker in WORKERS:
        symbol = re.escape(selected[worker]['symbol'])
        matches = list(re.finditer(rf'\b{symbol}\([^;\n]*\)\s*\{{', text))
        assert len(matches) == 1, (worker, matches)
        starts.append((matches[0].start(), worker))
    seen = set()

    def mark(label):
        _, worker = max(loc for loc in starts if loc[0] < label.start())
        event = label[2]
        assert (worker, event) not in seen, (worker, event)
        seen.add((worker, event))
        return f'{label[1]} ; ++{counter_name(worker, event)};'

    # Hook the label body, not the edge(s) that mention the label.
    text = re.sub(r'(\b\w+_motion_(init|advance):)\s*;', mark, text)
    assert seen == {(worker, event) for worker in WORKERS for event in EVENTS}, seen
    counters = ', '.join(counter_name(worker, event) for worker in WORKERS for event in EVENTS)
    target.write_text(f'#include <stdint.h>\nuint64_t {counters};\n' + text)


def check(lean, out):
    inputs = [dict(bytes=list(bytes.fromhex(data)), start=str(cursor), x=str(x), y=str(y), mode=str(mode))
              for data, cursor, x, y, mode, _, _ in ROWS]
    report = json.loads(command(lean, '--run', '--', 'tests/integration/loop_plans/ValidateMotion.lean',
                                HERE / 'motion.vive', DIVISION, out, stdin=json.dumps(inputs) + '\n'))
    assert report['reference'] == [list(row[-2]) for row in ROWS], report
    # All-path reach is positive evidence but still does not authorize a moved divide.
    expected = {
        'same_site': ('original-site', True),
        'div_guarded': ('exit-bypass', False),
        'div_cycle': ('source-avoiding-cycle', False),
        'div_call': ('unknown-call-completion', False),
        'div_changed': ('changed-operand-definition', False),
        'div_diamond': ('all-paths', False),
        'exhausted_diamond': ('budget', False),
        'total_guarded': ('total', True),
    }
    assert report['anticipation'] == {
        key: {'class': kind, 'authorized': authorized} for key, (kind, authorized) in expected.items()
    }, report['anticipation']
    selected = {row['worker']: row for row in report['plans']}
    assert len(report['plans']) == 2 and set(selected) == set(WORKERS), selected
    assert [(selected[n]['entry'], selected[n]['sites'], selected[n]['backedges']) for n in WORKERS] == [
        ('guarded', 3, 2), ('peeled', 3, 1)], selected
    for flag in ('on', 'off'):
        source = out / (flag + '.c')
        for opt in ('-O0', '-O2'):
            preprocessed = command('clang', opt, '-E', '-P', '-I', CORE / 'runtime', source)
            found = len(re.findall(r'\b\w+_motion_init:', preprocessed))
            assert found == (2 if flag == 'on' and opt == '-O2' else 0), (flag, opt, found)
            image, _, _ = build(source, opt)
            native_rows(image)
    trace = out / 'trace.c'
    traced_copy(out / 'on.c', trace, selected)
    native_rows(build(trace, '-O2')[0], traced=True)

    grouped = [
        ('div_guarded', [Case('div_guarded', (8, 0), (19,)), Case('div_guarded', (8, 2), (4,))]),
        ('div_early', [Case('div_early', (8, 0), None), Case('div_early', (8, 2), (4,))]),
    ]
    reference(lean, DIVISION, [case for _, cases in grouped for case in cases])
    for name, cases in grouped:
        source = out / (name + '.c')
        symbol = 'vive_' + name
        source.write_text(command(lean, '--run', '--', 'NativeMain.lean', 'export', DIVISION, name, symbol))
        for opt in ('-O0', '-O2'):
            word_call(getattr(build(source, opt)[0], symbol), cases, 1)
    print(f'Core placement: {len(ROWS)} Reference, {4 * len(ROWS)} untouched native, '
          f'{len(ROWS)} instrumented native; 4 Reference and 8 native checked-division controls')
    print('Anticipation:', report['anticipation'])
    print('Selected:', report['plans'])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -B check_motion_placement.py LEAN (assertions enabled)')
    with tempfile.TemporaryDirectory(prefix='vive-motion-placement-') as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
