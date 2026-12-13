"""Read and close outcomes of a retained reader, including a provider-supplied count."""
import json
import re
import subprocess
import unittest

from surface.tests.fixtures import loop_cleanup as loop
from surface.tests.fixtures.packages import workspace
from surface.tools.native_frontend import request

HERE = loop.HERE.parents[1] / 'count-iteration'
SOURCE = (HERE / 'current.vive').read_text().replace('../failure-scope/loops/', '')


def outlined(source):
    def change(match):
        indent = match[1]
        return '\n'.join(indent + line for line in (
            'saved := word(limit)', 'cursor := 0', 'while cursor < saved',
            '  i := cursor', '  cursor += 1'))
    return re.sub(r'^( +)for i in \.\.word\(limit\)$', change, source, flags=re.M)


def observer(entry):
    mode = 'BoundMode' if entry == 'bound' else 'Mode'
    return f'''import "reader.vive" as r
pub fn observe(limit:r.Count, mode:r.{mode}, value:r.Byte) -> tag first second:word
  answer := r.{entry}(limit,mode,value)?
  match answer
    Ok(value) => return 0,word(value),0
    Read(code) => return 1,word(code),0
    Cleanup(code) => return 2,word(code),0
    Both(primary,secondary) => return 3,word(primary),word(secondary)
    Open(code) => return 4,word(code),0
'''


def replay(test, source, suite):
    rows = json.loads((HERE / suite / 'observations.json').read_text())['cases']
    with workspace() as work:
        (work / 'reader.vive').write_text(source)
        provider = work / 'provider.vive'
        path = work / 'entry.vive'
        for entry in sorted({row['entry'] for row in rows}):
            path.write_text(observer('bound' if suite == 'bound' else entry))
            provider.write_bytes((loop.HERE / provider.name).read_bytes())
            binary = loop.compile_observer(work, path, provider, HERE / 'preserved/observer.c')
            for row in rows:
                if entry != row['entry']:
                    continue
                with test.subTest(case=row['id']):
                    output = subprocess.check_output([binary, *map(str, loop.controls.inputs(row))])
                    test.assertEqual(json.loads(output), row['expected_native'])
                    provider.write_text(loop.reference_provider(row))
                    actual = request('run', path=path, entry='observe', inputs=row['inputs'])
                    expected = row['expected_reference']
                    test.assertEqual(actual['observation'], {
                        'status': 'ok' if expected['ok'] else 'err',
                        'result': expected['words'] or None,
                    })


class CountResourceSource(unittest.TestCase):
    def test_legacy_and_provider_supplied_counts(self):
        for suite in ('legacy', 'bound'):
            for source in (SOURCE, outlined(SOURCE)):
                with self.subTest(suite=suite, counted=source == SOURCE):
                    replay(self, source, suite)
