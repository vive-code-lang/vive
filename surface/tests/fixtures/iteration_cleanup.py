"""Counted, repeated, nested and unrolled reader loops with independent actors."""
from importlib import import_module
import json
import os
import re
import subprocess
from textwrap import indent

from surface.tests.fixtures.core import collection_rows
from surface.tests.fixtures.packages import ROOT, workspace
from surface.tools.native_frontend import request

CORE = ROOT / 'core'
OWNERS = ROOT / 'surface/tests/resources/iteration-local-owners'
OUTCOMES = OWNERS.with_name('iteration-local-outcomes')
SOURCE = (OWNERS / 'reader.vive').read_text()
model = import_module('surface.tests.resources.iteration-local-owners.sources')


def forms(source, bound):
    start, body = source.split('  for i in 0..word(limit)\n')
    tail = '\n  return Ok(total)\n'
    body, end = body.split(tail)
    tail += end
    yield 'count', source
    advance = '  cursor:word := 0\n  while cursor < word(limit)\n    i := cursor\n    cursor += 1\n'
    yield 'while', start + advance + body + tail
    nested = '  for outer in 0..1\n    for i in 0..word(limit)\n'
    yield 'nested', start + nested + indent(body, '  ') + tail
    # Each successful path advances at its last statement. A break returns the final total.
    step = re.sub(r'^ +if i == 0 continue\n', '', body, flags=re.M).replace(' break', ' return Ok(total)')
    copies = [f'  if limit > {n}\n    i:word := {n}\n' + step for n in range(bound)]
    yield 'unrolled', start + '\n'.join(copies) + tail


def reference_provider(script):
    return re.sub(r'^(resource |proc )', r'pub \1', model.reference_source(script), flags=re.M)


def run(source, entry, inputs, *, script=None):
    if script is None:
        script = dict(open_error_at=4, read_error_at=4, close_error_at=4)
    with workspace() as work:
        path = work / 'reader.vive'
        path.write_text(source)
        (work / 'provider.vive').write_text(reference_provider(script))
        return request('run', path=path, entry=entry, inputs=inputs)['observation']


def cases(packet):
    return json.loads((packet / 'CASES.json').read_text())


def reader_actors():
    actors = {row['id']: row['expected']['actor'] for row in cases(OWNERS)['rows']}
    return actors | cases(OUTCOMES)['new_actors']


def reader_controls(script):
    return [script[name + '_error_at'] for name in ('open', 'read', 'close')]


def replay(test, packet):
    actors = reader_actors()
    histories = []
    for row in cases(packet)['rows']:
        actor = actors[row.get('actor_new', row.get('actor_ref', row['id']))]
        script = row['script']
        histories.append((row, actor, reader_controls(script), reference_provider(script)))
    check_histories(test, forms(SOURCE, 3), histories, source=OWNERS, host=packet / 'host.c',
                    actor=OWNERS / 'actor.c', trusted=OWNERS, report=packet == OUTCOMES)


def check_histories(test, programs, histories, *, source, host, actor, trusted, report=False):
    entry = 'observe_report' if report else 'observe_result'
    symbol = 'vive_iteration_report_run' if report else 'vive_iteration_run'
    observer = (OWNERS / 'observe.vive').read_text()
    if not report:
        observer = observer.split('pub fn observe_report')[0]
    for form, text in programs:
        with workspace() as root:
            for module in {source, trusted}:
                dest = root / module.name
                dest.mkdir()
                (dest / 'provider.vive').write_bytes((module / 'provider.vive').read_bytes())
            work = root / source.name
            (work / 'reader.vive').write_text(text)
            path = work / 'observe.vive'
            path.write_text(observer)
            generated = work / 'reader.c'
            generated.write_bytes(subprocess.check_output([
                CORE / '.lake/build/bin/nativeC', 'export', path, entry, symbol,
                '--trust-foreign-module', root / trusted.name / 'provider.vive']))
            binary = work / 'host'
            subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', CORE / 'runtime',
                            '-I', actor.parent, actor, host, generated, '-o', binary], check=True)
            for row, events, controls, provider in histories:
                with test.subTest(form=form, case=row['id']):
                    expected = row['expected']
                    output = json.loads(subprocess.check_output([binary, *map(str, row['inputs'] + controls)]))
                    test.assertEqual(output, dict(ok=expected['ok'], words=expected['words'],
                                                  raw_words=expected['raw_words'], actor=events))
                    (work / 'provider.vive').write_text(provider)
                    result, = collection_rows(path, [row], entry=entry)
                    test.assertEqual(result, dict(status='returned' if expected['ok'] else 'trap', fault=None,
                                                  words=expected['words'], elements_held=expected['elements_held'],
                                                  allocation_attempts=0))
