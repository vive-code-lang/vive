"""Replay independently specified reader-loop outcomes with two file providers."""
from importlib import import_module
import json
import os
import re
import subprocess

from surface.tests.fixtures.packages import ROOT, workspace
from surface.tools.native_frontend import request

controls = import_module('surface.tests.resources.failure-scope.loops.controls')
HERE = ROOT / 'surface/tests/resources/failure-scope/loops'
SOURCE = HERE / 'reader.vive'
READER = SOURCE.read_text()
CORE = ROOT / 'core'


def loop(body):
    start = READER.index('    while i < limit')
    end = READER.index('\n    on fail fail', start)
    return READER[:start] + '    while i < limit\n' + body + READER[end:]


def reference_provider(case):
    # Keep the independent read-position model. Only the visibility defaults changed.
    provider = re.sub(r'^(resource |proc )', r'pub \1', controls.baseline.model(case), flags=re.M)
    return provider.replace('private proc ', 'proc ')


def reference(work, case, *, entry, replace):
    (work / 'provider.vive').write_text(reference_provider(case))
    return request('run', path=work / 'reader.vive', entry=entry,
                   inputs=[*case['inputs'], replace])['observation']


def native(work, entry, policy):
    provider = work / 'provider.vive'
    provider.write_bytes((HERE / provider.name).read_bytes())
    path = work / 'entry.vive'
    path.write_text(f'''import "reader.vive" as reader
pub fn observe(limit:reader.Count, mode:reader.Mode, value:reader.Byte) -> tag payload:word
  reply := reader.{entry}(limit,mode,value,{'true' if policy == 'replace' else 'false'})?
  match reply
    Ok(v) => return 0,word(v)
    Err(code) => return 1,word(code)
''')
    return compile_observer(work, path, provider, HERE / 'observer.c')


def compile_observer(work, path, provider, observer, *flags):
    generated = work / 'loop.c'
    generated.write_bytes(subprocess.check_output([
        CORE / '.lake/build/bin/nativeC', 'export', path, 'observe', 'vive_loop',
        '--trust-foreign-module', provider]))
    binary = work / 'observer'
    subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', CORE / 'runtime',
                    *flags, observer, generated, '-o', binary], check=True)
    return binary


def replay(test, source, *suites):
    with workspace() as work:
        (work / 'reader.vive').write_text(source)
        for policy in ('keep', 'replace'):
            rows = [row for suite in suites for row in controls.corpus(suite)[policy]]
            for entry in sorted({r['entry'] for r in rows}):
                binary = native(work, entry, policy)
                for row in rows:
                    if row['entry'] != entry:
                        continue
                    with test.subTest(policy=policy, case=row['id']):
                        expected = row['expected']
                        output = subprocess.check_output([binary, *map(str, controls.inputs(row))])
                        test.assertEqual(json.loads(output), expected)
                        result = reference(work, row, entry=entry, replace=policy == 'replace')
                        if expected['status'] == 'trap':
                            test.assertEqual(result, dict(status='err', result=None))
                        else:
                            tag = expected['variant']
                            value = expected['value' if tag == 'Ok' else 'error']
                            test.assertEqual(result, dict(status='ok', result=dict(tag=tag, payload=[value])))
