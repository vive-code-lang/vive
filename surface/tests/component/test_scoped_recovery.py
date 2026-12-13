"""Replay a checked body edit against independent file histories and two neighboring callers."""
import json
import os
import subprocess
import unittest

from surface.tests.fixtures.core import collection_rows
from surface.tests.fixtures.loop_cleanup import controls
from surface.tests.fixtures.packages import ROOT, workspace
from surface.tests.fixtures.scope_recovery import HISTORIES, PROVIDER, SOURCE, edit, inspect, line_of, model, stage
from surface.tools.native_frontend import request

OBSERVER = '''import "reader.vive" as s

pub fn project(input:word) -> tag payload:word
  match s.run(s.Code(input))?
    Ok(value) => return 0,word(value)
    Err(code) => return 1,word(code)

pub fn observe(input reserved last:word) -> tag payload padding:word
  t,v := project(input)?
  return t,v,0
'''


def build(path, provider):
    generated = path.with_suffix('.c')
    generated.write_bytes(subprocess.check_output([
        ROOT / 'core/.lake/build/bin/nativeC', 'export', path, 'observe', 'vive_loop',
        '--trust-foreign-module', provider]))
    binary = path.with_name('observer')
    subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-DVIVE_OBSERVER_REPORT',
                    '-I', ROOT / 'core/runtime', generated, ROOT / 'surface/authoring/count-resource/observer.c',
                    '-o', binary], check=True)
    return binary


class ScopedRecoveryPrerequisites(unittest.TestCase):
    def test_recovery_consumes_the_reader_before_either_return(self):
        line = line_of(SOURCE, 'return Ok(0)')
        call = next(s for s in inspect(SOURCE, line - 1) if s['call'])
        self.assertIn('h', call['owners'])
        for returned in (line, line + 1):
            for site in inspect(SOURCE, returned):
                self.assertNotIn('h', site['owners'])

    def test_body_edit_preserves_the_caller_and_changes_only_the_selected_fallback(self):
        for edition in sorted({row['edition'] for row in HISTORIES}):
            with workspace() as work:
                path, provider = stage(work, edition)
                api = request('api', path=path)
                meta = edit(path, 'inspect')
                body = meta['body']
                before = body[:body.index('    if recover')] + body[body.index('    prior:Reply'):]
                observer = path.with_name('observe.vive')
                observer.write_text(OBSERVER)
                replacement = work / 'worker.body'
                for version, selected in [('before', before), ('intended', body)]:
                    provider.write_bytes(PROVIDER.read_bytes())
                    replacement.write_text(selected)
                    meta = edit(path, 'apply', '--expect', meta['revision'], '--body-file', replacement)
                    self.assertEqual(request('api', path=path), api)
                    binary = build(observer, provider)
                    for row in HISTORIES:
                        if row['edition'] != edition:
                            continue
                        with self.subTest(case=row['id'], version=version):
                            expected = row[version]
                            args = controls.inputs(dict(provider=row['provider'], inputs=[row['input'], 0, 0]))
                            actual = json.loads(subprocess.check_output([binary, *map(str, args)]))
                            self.assertEqual({k: actual[k] for k in ('ok', 'words', 'outputs_after')},
                                             expected['native'])
                            self.assertEqual(actual['events'], expected['events'])
                            self.assert_custody(actual, expected)
                            model(provider, row['provider'])
                            ref, = collection_rows(observer, [dict(inputs=[row['input']])], entry='project')
                            self.assertEqual(dict(ok=ref['status'] == 'returned', words=ref['words'],
                                                  fault=ref['fault']), expected['reference'])

    def assert_custody(self, actual, expected):
        counters = ('acquisitions', 'read_attempts', 'close_attempts', 'finalizations', 'live')
        self.assertEqual([actual[k] for k in counters], expected['custody'])
        physical = actual['physical']
        if actual['acquisitions']:
            self.assertTrue(physical['read_and_close_use_exact_opened_file'])
        before = physical['live_before_open']
        trace = [0 if before is None else before, physical['live_after_open'],
                 *(physical['live_at_each_read'] or [None]),
                 physical['live_before_close'], physical['live_after_close'], actual['live']]
        self.assertEqual([{None: None, 0: [], 1: ['O']}[s] for s in trace], expected['owner_trace'])


if __name__ == '__main__':
    unittest.main()
