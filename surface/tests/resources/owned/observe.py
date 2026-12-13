"""Replay the authored owner policy against the file actor's independent records."""
from collections import defaultdict
import json
import os
from pathlib import Path
import tempfile

from surface.tests.fixtures.word_observers import CORE, reference, run
from surface.tests.resources.exit_policy_cases import controls, inputs, reference_expected
from surface.tests.resources.exit_policy_model import source as model

HERE = Path(__file__).resolve().parent
PROGRAM = (HERE / 'policy.vive').read_text()
PROVIDER = HERE.parent / 'exit-policy-foreign.vive'


def cases():
    for name, entry in [('../exit-policy', 'ordinary'), ('holdouts', 'ordinary'),
                        ('mapping-cases', 'mapped')]:
        for row in json.loads((HERE / (name + '.json')).read_text())['cases']:
            profile = row.get('profile')
            program = PROGRAM.replace('0..=63', '0..=7') if profile == 'narrow' else PROGRAM
            yield program, 'argument' if profile == 'argument' else entry, row


def write(work, program, provider):
    path = work / 'policy.vive'
    path.write_text(program.replace('../exit-policy-foreign.vive', provider))
    return path


def modeled(work):
    groups = defaultdict(list)
    for program, entry, row in cases():
        expected = reference_expected(row)
        groups[program, model(row)].append((entry, dict(
            id=row['id'], inputs=expected['inputs'], expected=dict(
                words=expected['words'], native_ok=expected['ok'], reference_elements_held=0))))
    for (program, provider), rows in groups.items():
        (work / 'model.vive').write_text(provider)
        yield write(work, program, 'model.vive'), rows


def native(work):
    groups = defaultdict(list)
    for program, entry, row in cases():
        groups[program, entry].append(row)
    sink, binary = work / 'policy.c', work / 'observe'
    for (program, entry), rows in groups.items():
        path = write(work, program, os.path.relpath(PROVIDER, work))
        sink.write_text(run(CORE / '.lake/build/bin/nativeC', 'export', path, entry,
                            'vive_exit_policy', '--trust-foreign-module', PROVIDER))
        for flags in (['-O0'], ['-O2'],
                      ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']):
            run(os.environ.get('CC', 'cc'), '-std=c11', *flags, '-I', CORE / 'runtime',
                sink, HERE.parent / 'exit-policy-adapter.c', '-o', binary)
            for row in rows:
                got = json.loads(run(binary, *inputs(row), *controls(row)))
                assert got == row['expected'], (entry, row['id'], got, row['expected'])
            print(f"Matched {len(rows)} native histories for {entry} with {' '.join(flags)}.")


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        native(work)
        for path, rows in modeled(work):
            reference(work, rows, path)
        print(f"Matched {len(list(cases()))} Reference cases.")
