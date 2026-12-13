"""Readonly word-span replay with independent literal outputs and typed native calls."""
import argparse
import ctypes
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess

from scripts.lean_tools import lake_for

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
TOOLS = CORE / '.lake/build/bin'
REFERENCE = ROOT / 'surface/tests/libraries/word-spans/SpanReference.lean'


@dataclass
class Entry:
    name: str
    outputs: int
    cases: list[dict]


def run(argv, cwd=ROOT):
    return subprocess.check_output(list(map(str, argv)), cwd=cwd, text=True)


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


def routes(project, names, work):
    """Exercise the authored exports and the same names through a relocated bundle."""
    yield 'source', project, {name: name for name in names}
    out = work / 'exports'
    flags = [arg for name in names for arg in ('--entry', name)]
    run([ROOT/'vive', 'emit-core-exports', project, *flags, '--bundle', '--output-dir', out])
    manifest = json.loads((out/'manifest.json').read_text())
    entries = {e['entry']: e['core_entry'] for e in manifest['entries']}
    yield 'bundle', out / manifest['core_module'], entries


def libraries(source, names, directory, cc):
    """Build the status ABI to test both values and untouched refusal slots."""
    targets = [arg for name, worker in names.items() for arg in (worker, 'vive_' + name)]
    run([TOOLS/'nativeC', 'export-many', source, directory, *targets])
    units = [directory / ('vive_' + name + '.c') for name in names]
    for optimization in ('O0', 'O3'):
        path = directory / (optimization + '.so')
        run([cc, '-std=c11', '-' + optimization, '-fPIC', '-shared', '-I', CORE/'runtime', *units, '-o', path])
        yield optimization, path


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


def main(project, entries):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lake')
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    lake = lake_for(CORE, args.lake)
    work = args.output.resolve()
    work.mkdir(parents=True)
    report = dict(revision=run(['git', 'rev-parse', 'HEAD']).strip(), reference=[], native=[])
    rows = [(e.name, r) for e in entries for r in e.cases]
    try:
        for route, source, names in routes(project, [e.name for e in entries], work):
            tape = work / (route + '.json')
            ref = reference(source, names, rows, tape, lake)
            report['reference'].extend(dict(route=route, **r) for r in ref)
            for opt, lib in libraries(source, names, work/route, args.cc):
                for e in entries:
                    report['native'].extend(dict(entry=e.name, route=route, optimization=opt, **r)
                                            for r in observe(lib, e, 'vive_' + e.name))
        report['status'] = 'passed'
        print(f"{len(report['reference'])} Reference and {len(report['native'])} native observations passed.")
    except Exception as error:
        report.update(status='failed', error=str(error))
        raise
    finally:
        (work/'report.json').write_text(json.dumps(report, indent=2) + '\n')
