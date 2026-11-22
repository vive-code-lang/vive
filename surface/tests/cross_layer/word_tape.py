"""Readonly word-span replay with independent literal outputs and typed native calls."""
import ctypes
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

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


def observe(library, entry):
    word = ctypes.c_uint64
    pointer = ctypes.POINTER(word)
    function = ctypes.CDLL(str(library)).vive_word_tape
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


def check(project, entries, work, *, lake, cc, report, save,
          core_library=None, core_query=None):
    extra = []
    if core_library is not None:
        extra += ['--core-library', str(core_library)]
    if core_query is not None:
        extra += ['--core-query', core_query]
    if core_library is not None:
        extra += ['--lake', str(lake)]
    run([ROOT/'surface/vive', 'check', project, *extra])
    for entry in entries:
        for route in ['inline', 'shared']:
            out = work/route/entry.name
            out.mkdir(parents=True)
            program = out/'program.vive'
            api = run([ROOT/'surface/vive', 'api', project, '--entry', entry.name, *extra])
            (out/'api.json').write_text(api)
            run([ROOT/'surface/vive', 'emit-core-export', project, '--entry', entry.name,
                 '--calls', route, '--output', program, *extra])
            run([TOOLS/'vive', 'check', program])
            tape = out/'inputs.json'
            tape.write_text(json.dumps([dict(id=row['id'], procedure='surface_export',
                backing=row['backing'], begin=row['begin'], end=row['end'], inputs=row['inputs'])
                for row in entry.cases]))
            observed = json.loads(run([lake, 'env', 'lean', '--run', REFERENCE, program, tape], CORE))
            expected = [dict(id=row['id'], ok=row['words'] is not None, words=row['words'] or [],
                fault=None, allocations=0, owners_created=0, owners_released=[], elements_held=0,
                byte_regions=[]) for row in entry.cases]
            if observed != expected:
                raise ValueError((entry.name, route, observed, expected))
            report['reference'].extend(dict(entry=entry.name, route=route, **row) for row in observed)
            unit = out/'export.c'
            unit.write_text(run([TOOLS/'nativeC', 'export', program, 'surface_export', 'vive_word_tape']))
            for optimization in ['O0', 'O3']:
                library = out/(optimization+'.so')
                run([cc, '-std=c11', '-'+optimization, '-fPIC', '-shared', '-I', CORE/'runtime', unit, '-o', library])
                observed = observe(library, entry)
                report['native'].extend(dict(entry=entry.name, route=route, optimization=optimization,
                                             **row) for row in observed)
                save()
        print(entry.name+': '+str(2*len(entry.cases))+' Reference, '+str(4*len(entry.cases))+' native', flush=True)
