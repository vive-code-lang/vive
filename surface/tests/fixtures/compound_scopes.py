"""Replay compound matches with the stack provider's model and real files."""
from importlib import import_module
import json
import os
import re
import subprocess

from surface.tests.fixtures.packages import ROOT, workspace
from surface.tools.native_frontend import request

SOURCE = ROOT / 'surface/tests/resources/compound-failure-scopes'
STACK = SOURCE.parent / 'stack-four'
CORE = ROOT / 'core'
model = import_module('surface.tests.resources.stack-four.model')


def statement_control(source, parameters):
    """Move each two-arm selection to a helper that returns from a statement match."""
    lines = source.splitlines()
    names = ','.join(name for name, _ in parameters)
    inputs = ','.join(name + ':' + ty for name, ty in parameters)
    for ty in ('Choice', 'Pair'):
        first = next(i for i, row in enumerate(lines) if row.startswith(f'      picked:{ty} := match '))
        expression = lines[first].split(' := ', 1)[1]
        arms = lines[first + 1:first + 3]
        lines[first:first + 3] = [f'      picked := select{ty}({names})?']
        lines += [f'fn select{ty}({inputs}):{ty}', '  ' + expression]
        lines.extend('    ' + arm.strip().replace(' => ', ' => return ') for arm in arms)
    return '\n'.join(lines) + '\n'


def observers(shape, prefix, domains):
    return ''.join(f"""
pub fn observe_{policy}(flow:{prefix}{domains[0]}, gate:{prefix}{domains[1]}) -> tag payload:word
  reply := {shape}_{policy}(flow,gate)?
  match reply
    Ok(value) => return 0,word(value)
    Err(error) => return 1,word(error)
""" for policy in ('keep', 'replace'))


def native_observer(work, path, provider):
    binary = work / 'observer'
    subprocess.run([CORE / '.lake/build/bin/nativeC', 'export-many', path, work,
                    'observe_keep', 'vive_stack408_run3', 'observe_replace', 'vive_stack408_run4',
                    '--trust-foreign-module', provider], check=True)
    subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', CORE / 'runtime',
                    '-include', STACK / 'CALLER.h', '-include', STACK / 'PROVIDERS.h',
                    STACK / 'observer.c', *work.glob('*.c'), '-o', binary], check=True)
    return binary


def replay(test, packet, *, imported, worker=None, domains=('Flow', 'Gate'), parameters=(('gate', 'Gate'),)):
    cases = json.loads((packet / 'CASES.json').read_text())['rows']
    if worker is None:
        worker = (SOURCE / 'worker.vive').read_text()
    outlined = statement_control(worker, parameters)
    for shape in ('record', 'named'):
        profiles = []
        for body in (worker, outlined):
            with workspace() as work:
                path = work / 'worker.vive'
                path.write_text(body)
                if imported:
                    path = work / 'entry.vive'
                    path.write_bytes((SOURCE / path.name).read_bytes())
                path.write_text(path.read_text() + observers(shape, 'w.' if imported else '', domains))
                provider = work / 'provider.vive'
                provider.write_bytes((SOURCE / provider.name).read_bytes())
                profiles.append(request('api', path=path))
                binary = native_observer(work, path, provider)
                for row in cases:
                    if row['shape'] != shape:
                        continue
                    with test.subTest(row=row['id'], compound=body == worker):
                        policy = row['entry'].split('_')[-1]
                        control = row['provider']
                        expected = row['expected']
                        words = expected['words']
                        selector = '3' if policy == 'keep' else '4'
                        actual = json.loads(subprocess.check_output(
                            [binary, selector, *map(str, row['inputs']), *model.native_args(control)]))
                        test.assertEqual(actual, {
                            'status': 'returned' if expected['returned'] else 'trap',
                            'words': words or [], 'raw_words': words or [987654321, 987654322],
                            'events': expected['events'], 'finalizations': expected['finalizations'],
                            'live': expected['live'],
                        })
                        # Publish the model's existing raw clauses to the importing worker.
                        provider.write_text(re.sub(r'^(resource |proc )', r'pub \1', model.core(control), flags=re.M))
                        ref = request('run', path=path, entry='observe_' + policy, inputs=row['inputs'])
                        test.assertEqual(ref['observation'], dict(status='ok' if expected['returned'] else 'err',
                                                                  result=words))
        test.assertEqual(*profiles)
