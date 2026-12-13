"""Readonly word-span replay with independent literal outputs and typed native calls."""
import ctypes
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess

from surface.tests.cross_layer import view_clients

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
REFERENCE = ROOT / 'surface/tests/libraries/word-spans/SpanReference.lean'


@dataclass
class Entry:
    name: str
    outputs: int
    cases: list[dict]


def observe(library, entry, symbol='vive_word_tape'):
    word = ctypes.c_uint64
    pointer = ctypes.POINTER(word)
    function = getattr(ctypes.CDLL(str(library)), symbol)
    function.restype = ctypes.c_bool
    function.argtypes = [pointer, ctypes.c_size_t, *[word]*len(entry.cases[0]['inputs']),
                         *[pointer]*entry.outputs]
    prefix, suffix = [0x123456789abcdef0, 0xfedcba9876543210], [0xa5a5a5a5a5a5a5a5]
    sentinels = [0xeb0900febcfd0000+i for i in range(entry.outputs)]
    observed = []
    for row in entry.cases:
        values = [*prefix, *row['backing'], *suffix]
        backing = (word*len(values))(*values)
        outputs = [word(value) for value in sentinels]
        incoming = ctypes.cast(ctypes.byref(backing, (len(prefix)+row['begin'])*8), pointer)
        ok = function(incoming, row['end']-row['begin'], *row['inputs'],
                      *[ctypes.byref(value) for value in outputs])
        actual = dict(id=row['id'], ok=ok, raw_outputs=[value.value for value in outputs],
                      backing=list(backing))
        expected = dict(id=row['id'], ok=row['words'] is not None,
            raw_outputs=row['words'] if row['words'] is not None else sentinels, backing=values)
        if actual != expected:
            raise ValueError((entry.name, actual, expected))
        observed.append(actual)
    return observed


def reference(source, names, rows, tape, lake):
    inputs = [dict(id=r['id'], procedure=names[entry], backing=r['backing'], begin=r['begin'],
                   end=r['end'], inputs=r['inputs']) for entry, r in rows]
    tape.write_text(json.dumps(inputs))
    observed = json.loads(subprocess.check_output([lake, 'env', 'lean', '--run', REFERENCE, source, tape],
                          cwd=CORE, env=dict(os.environ, VIVE_LIBRARY_ROOT=str(ROOT))))
    for (name, row), actual in zip(rows, observed, strict=True):
        expected = dict(id=row['id'], ok=row['words'] is not None, words=row['words'] or [],
                        fault=None, allocations=0, owners_created=0, owners_released=[],
                        elements_held=0, byte_regions=[])
        if actual != expected:
            raise ValueError((name, actual, expected))
        yield dict(entry=name, **actual)


def check(project, entries, work, *, lake, cc, report):
    rows = [(e.name, r) for e in entries for r in e.cases]
    for route, source, names in view_clients.routes(project, [e.name for e in entries], work):
        ref = reference(source, names, rows, work / (route + '.json'), lake)
        report['reference'].extend(dict(route=route, **r) for r in ref)
        for opt, lib in view_clients.libraries(source, names, work/route, cc):
            for e in entries:
                report['native'].extend(dict(entry=e.name, route=route, optimization=opt, **r)
                                        for r in observe(lib, e, 'vive_' + e.name))


def main(project, entries):
    view_clients.main(check, [(project, entries)])
