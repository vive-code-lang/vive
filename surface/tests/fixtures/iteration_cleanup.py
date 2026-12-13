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
    step = body.replace('      if i == 0 continue\n', '').replace('i == 1 break', 'i == 1 return Ok(total)')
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


def replay(test, packet, entry, symbol):
    owners = json.loads((OWNERS / 'CASES.json').read_text())
    suite = json.loads((packet / 'CASES.json').read_text())
    actors = {row['id']: row['expected']['actor'] for row in owners['rows']}
    actors.update(suite.get('new_actors', {}))
    for form, source in forms(SOURCE, 3):
        with workspace() as work:
            (work / 'reader.vive').write_text(source)
            provider = work / 'provider.vive'
            provider.write_bytes((OWNERS / provider.name).read_bytes())
            path = work / 'observe.vive'
            path.write_bytes((OWNERS / path.name).read_bytes())
            generated = work / 'reader.c'
            generated.write_bytes(subprocess.check_output([
                CORE / '.lake/build/bin/nativeC', 'export', path, entry, symbol,
                '--trust-foreign-module', provider]))
            host = work / 'host'
            subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', CORE / 'runtime',
                            '-I', OWNERS, OWNERS / 'actor.c', packet / 'host.c', generated, '-o', host],
                           check=True)
            for row in suite['rows']:
                with test.subTest(form=form, case=row['id']):
                    script, expected = row['script'], row['expected']
                    controls = [script[name + '_error_at'] for name in ('open', 'read', 'close')]
                    output = json.loads(subprocess.check_output([host, *map(str, row['inputs'] + controls)]))
                    actor = actors[row.get('actor_new', row.get('actor_ref', row['id']))]
                    test.assertEqual(output, dict(ok=expected['ok'], words=expected['words'],
                                                  raw_words=expected['raw_words'], actor=actor))
                    provider.write_text(reference_provider(script))
                    result, = collection_rows(path, [row], entry=entry)
                    test.assertEqual(result, dict(status='returned' if expected['ok'] else 'trap', fault=None,
                                                  words=expected['words'], elements_held=expected['elements_held'],
                                                  allocation_attempts=0))
