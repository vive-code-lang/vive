#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Bounded Reference and emitted-C observations for the existing scatter root."""
import ctypes as c
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import sys
import tempfile

from check_experiments import CORE, command

SOURCE = CORE / 'tests/integration/typed_lanes/maps.vive'
WIDTH = 8


@dataclass(frozen=True)
class Case:
    name: str
    source: bytes
    size: int
    reject: int
    ok: bool
    complete: int
    high_only: int | None
    groups: tuple[tuple[int, bool], ...] = ()

    def expected(self):
        stores = []
        for row in range(self.complete):
            byte = self.source[row]
            stores.extend([(8*row+4, bytes([0,byte])), (8*row+1, bytes([byte]))])
        if self.high_only is not None:
            stores.append((8*self.high_only+4, bytes([0,self.source[self.high_only]])))
        data = bytearray(b'\xad' * self.size)
        for offset, payload in stores:
            data[offset:offset+len(payload)] = payload
        return stores, bytes(data)


ROWS = bytes(range(1,34))
CASES = (
    Case('preflight', b'\x07', 7, 8, False, 0, None),
    Case('high-before-refusal', b'\x07', 8, 7, False, 0, 0),
    Case('one-success', b'\x07', 8, 8, True, 1, None),
    Case('inside-group', ROWS, 264, 19, False, 18, 18, ((0,True),(8,True),(16,False))),
    Case('group-tail', ROWS, 264, 0, True, 33, None, ((0,True),(8,True),(16,True),(24,True))),
)

RECORDER = r'''
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
struct event { size_t tag, index, width, value; };
static struct event tape[128];
static size_t used, capacity;
static const uint8_t *base;
void trace_reset(const uint8_t *dst, size_t count) { base = dst; capacity = count; used = 0; }
size_t trace_count(void) { return used; }
const struct event *trace_records(void) { return tape; }
static void record(size_t tag, size_t index, size_t width, size_t value) {
    if (used == sizeof tape / sizeof *tape) abort();
    tape[used++] = (struct event){tag, index, width, value};
}
static void wrote(const uint8_t *dst, size_t width) {
    if (width < 1 || width > 2 || (uintptr_t)dst < (uintptr_t)base) abort();
    size_t index = (uintptr_t)dst - (uintptr_t)base;
    if (index > capacity || width > capacity - index) abort();
    record(0, index, width, dst[0] | (width == 1 ? 0 : (size_t)dst[1] << 8));
}
static void observed_copy(uint8_t *dst, const void *src, size_t width) {
    memcpy(dst, src, width);
    wrote(dst, width);
}
'''


IDENT = r'[A-Za-z_][A-Za-z_0-9]*'
GROUP_COPY = re.compile(r'\(memcpy\)\((?P<dst>'+IDENT+r'\.data \+ [^\n;,]+), '
                        r'(?P<src>[^\n;,]+), (?P<width>[12])\);')
REFUSE = 'if (!lane_ok) break;'


def mutate(unit):
    # Inject raw stores of the same shape as an emitted lane copy.
    highs = {m['dst'] for m in GROUP_COPY.finditer(unit)
             if m['src'] == 'lane_bytes + lane * 2' and m['width'] == '2'}
    first, = highs  # Normal and admitted-loan bodies use the same checked cursor.
    dst = re.sub(r'\blane\b', '0', first)
    assert REFUSE in unit
    return unit.replace(REFUSE, f'if (!lane_ok) {{ uint8_t saved[2]; memcpy(saved, {dst}, 2); '
                        f'(memcpy)({dst}, lane_bytes, 2); (memcpy)({dst}, saved, 2); }}\n      {REFUSE}')


def instrument(unit, grouped):
    # Count the expected sites and trace the matching destination copy forms.
    # This is not a general C memory effect observer.
    ident = IDENT
    unit, n = re.subn(r'(\(memcpy\)\(('+ident+r'\.data \+ offset), &out_element, sizeof out_element\);)',
                      r'\1 wrote(\2, sizeof out_element);', unit)
    assert n == 1, ('native-endian high store', n)
    unit, n = re.subn(r'(\(('+ident+r'\.data \+ offset)\)\[1\] = \(uint8_t\)value;)',
                      r'\1 wrote(\2, 2);', unit)
    assert n == 1, ('portable high store', n)
    unit, n = re.subn(r'((?P<dst>'+ident+r'\.data\[[^\n;]+?\]) = \(uint8_t\)[^;]+;)',
                      r'\1 wrote(&(\g<dst>), 1);', unit)
    assert n == 1, ('scalar low store', n)
    batches = re.findall(r'uint64_t lane_count = ('+ident+r') < ', unit)
    assert bool(batches) == grouped
    if grouped:
        cursor, = set(batches)
        count = len(batches)
        assert unit.count(f'while (lane_count >= {WIDTH})') == count
        assert unit.count('uint8_t lane_ok = 1;') == count
        unit = unit.replace('uint8_t lane_ok = 1;', f'uint8_t lane_ok = 1; record(1, {cursor}, 0, 0);')
        sites = [(m['src'], m['width']) for m in GROUP_COPY.finditer(unit) if ' + lane * ' in m['src']]
        assert sites == [('lane_bytes + lane * 2','2'),('lane_bytes_1 + lane * 1','1')]*count, sites
        unit = GROUP_COPY.sub(r'observed_copy(\g<dst>, \g<src>, \g<width>);', unit)
        assert unit.count(REFUSE) == count
        unit = unit.replace(REFUSE, f'if (!lane_ok) {{ record(2, {cursor}, 0, 0); break; }} '
                            f'record(3, {cursor}, 0, 0);')
    return RECORDER + unit


class Event(c.Structure):
    _fields_ = [(name,c.c_size_t) for name in ('tag','index','width','value')]


def build(unit, name, opt, scratch):
    src = scratch / (name + '.c')
    image = scratch / (name + '.so')
    src.write_text(unit)
    command('clang','-std=c11','-Werror',opt,'-fPIC','-shared','-I',CORE/'runtime',src,'-o',image)
    return c.CDLL(str(image))


def run(image, case, traced):
    source = c.create_string_buffer(b'\xa9' + case.source + b'\xef')
    data = c.create_string_buffer(b'\xa9' + bytes([173])*case.size + b'\xef')
    dest = c.byref(data,1)
    if traced:
        image.trace_reset.argtypes = [c.c_void_p,c.c_size_t]
        image.trace_reset.restype = None
        image.trace_reset(dest,case.size)
    scatter = image.vive_scatter
    scatter.argtypes = [c.c_void_p,c.c_size_t,c.c_void_p,c.c_size_t,c.c_uint64,c.c_uint64]
    scatter.restype = c.c_bool
    result = scatter(c.byref(source,1),len(case.source),dest,case.size,len(case.source),case.reject)
    after = data.raw[1:-2]
    assert source.raw == b'\xa9' + case.source + b'\xef\x00'
    assert data.raw[:1] == b'\xa9' and data.raw[-2:] == b'\xef\x00'
    events = []
    if traced:
        image.trace_count.restype = c.c_size_t
        image.trace_records.restype = c.POINTER(Event)
        for event in image.trace_records()[:image.trace_count()]:
            payload = event.value.to_bytes(2,'little')[:event.width]
            events.append((event.tag,event.index,payload))
    return result, after, events


def check_tape(events, case, grouped):
    stores, _ = case.expected()
    cursor = 0
    first_scalar = 0
    for start, accepted in case.groups if grouped else ():
        assert events[cursor:cursor+2] == [(1,start,b''),(3 if accepted else 2,start,b'')], (case.name, events[cursor:cursor+2])
        cursor += 2
        if not accepted:
            break
        group = events[cursor:cursor+2*WIDTH]
        assert len(group) == 2*WIDTH and all(event[0] == 0 for event in group)
        # Compare rows only inside this fully authorized disjoint group. A
        # stable sort preserves each row's field order and multiplicity.
        expected = stores[2*start:2*(start+WIDTH)]
        assert [(offset,payload) for _,offset,payload in sorted(group,key=lambda item: item[1]//8)] == expected
        cursor += 2*WIDTH
        first_scalar = start+WIDTH
    assert events[cursor:] == [(0,offset,payload) for offset,payload in stores[2*first_scalar:]], (case.name, events[cursor:])


def check(lean, scratch):
    assert not os.environ.get('VIVE_LOOP_PROFILE'), 'use the ordinary loop profile'
    rows = [dict(source=list(case.source),size=case.size,reject=case.reject) for case in CASES]
    reference = command(lean,'--run','--','tests/integration/typed_lanes/PrefixTrace.lean',SOURCE,stdin=json.dumps(rows)+'\n')
    for case, row in zip(CASES,map(json.loads,reference.splitlines()),strict=True):
        stores, data = case.expected()
        assert row == dict(ok=case.ok,completedRows=case.complete,
                           writes=[[offset,list(value)] for offset,value in stores],destination=list(data)), (case.name,row)
    for grouped, flags in [(False,('--without','loop-lowering')), (True,())]:
        if grouped:
            report = json.loads(command(lean,'--run','--','FrontendMain.lean','opt','inspect',SOURCE,'scatter',
                                        '--through','loops','--json'))
            offers = [o for p in report['profiles'] for o in p['plan']['offers']
                      if o['kind']=='lanes' and o['disposition']=='selected']
            assert any(o['cost']['width']==WIDTH and
                       [(f['offset'],f['layout']) for f in o['laneOutput']['fields']]==[(4,'u16be'),(1,'u8')]
                       for o in offers), offers
        unit = command(lean,'--run','--','NativeMain.lean','export',SOURCE,'scatter','vive_scatter',*flags)
        observed = instrument(unit,grouped)
        for opt in ('-O0','-O2'):
            plain = build(unit,f'plain-{grouped}{opt}',opt,scratch)
            image = build(observed,f'trace-{grouped}{opt}',opt,scratch)
            for case in CASES:
                want = case.ok, case.expected()[1]
                assert run(plain,case,False)[:2] == want
                ok,data,events = run(image,case,True)
                assert (ok,data) == want
                # The emitted lane blocks are disabled by the C preprocessor at -O0.
                check_tape(events,case,grouped and opt == '-O2')
        if grouped:
            case = CASES[3]
            mutated = mutate(unit)
            traced_mutant = instrument(mutated,True)
            for opt in ('-O0','-O2'):
                unobserved = build(mutated,f'mutant-plain{opt}',opt,scratch)
                mutant = build(traced_mutant,f'mutant-trace{opt}',opt,scratch)
                want = case.ok, case.expected()[1]
                assert run(unobserved,case,False)[:2] == want
                ok,data,events = run(mutant,case,True)
                assert (ok,data) == want
                if opt == '-O0':
                    check_tape(events,case,False)
                    continue
                start = events.index((1,16,b''))
                assert events[start+1:start+4] == [(0,132,b'\x00\x11'),(0,132,b'\xad\xad'),(2,16,b'')]
                try:
                    check_tape(events,case,True)
                except AssertionError:
                    pass
                else:
                    raise AssertionError('equal-final-byte write/restore passed the trace oracle')
    print('Core: 5 Reference traces; 20 native endpoints and 20 emitted-C traces; equal-final-byte mutant detected at -O2 (scalar fallback at -O0)')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run without optimized Python assertions')
    if len(sys.argv) != 2:
        raise SystemExit('usage: check_commit_prefix.py LEAN')
    with tempfile.TemporaryDirectory(prefix='vive-commit-prefix-') as name:
        check(Path(sys.argv[1]).resolve(),Path(name))
