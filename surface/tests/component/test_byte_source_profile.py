"""Declared byte roles, nominal values and owner identities across imports."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, load, request

HERE = Path(__file__).resolve().parents[1] / 'libraries/borrowed-bytes/admission'
CANDIDATE = json.loads((HERE / 'candidate.json').read_text())
N = 'pub domain N = 0..=9\n'
PROBE = N + '''pub variant Reply = Err size:N | Ok size:N derive copy forget

pub fn run(input:bytes, first last:N):Reply
  if try invoke probe(input, word(first), word(last), size)
    return Ok(N(size)?)
  return Err(N(size)?)
'''


class ByteSourceProfile(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.source = self.root / 'source.vive'

    def test_unused_endpoints_check_domains_without_slicing(self):
        (self.root / 'reader.vive').write_text('pub fn keep(input:bytes):bool => true\n')
        variants = {
            'no-provider-root': N + 'pub fn run(input:bytes, first last:N):bool => true\n',
            'no-provider-helper': N + 'fn keep(input:bytes, first last:N):bool => true\n'
                                      'pub fn run(input:bytes, first last:N):bool => keep(..)?\n',
            'module-view': 'import reader as lib\n' + N +
                           'pub fn run(input:bytes, first last:N):bool => lib.keep(input)?\n',
        }
        for name, source in variants.items():
            self.source.write_text(source)
            for case in CANDIDATE['unused_root_cases']:
                with self.subTest(client=name, case=case['id']):
                    args = dict(path=self.source, entry='run', inputs=['hex:' + case['hex'], *case['inputs']])
                    if case['ok']:
                        result = request('run', **args)['observation']
                        self.assertEqual(result, dict(status='ok', result=bool(case['words'][0])))
                    else:
                        with self.assertRaisesRegex(Diagnostic, 'S_INPUT'):
                            request('run', **args)

    def test_provider_exits_remain_distinct_after_import(self):
        provider = (HERE.parent / 'window-outcomes/provider.vive').read_text()
        (self.root / 'library.vive').write_text(PROBE + provider)
        imported = ('import library as lib\n'
                    'pub fn run(input:bytes, first last:lib.N):lib.Reply => lib.run(..)?\n')
        for source in (PROBE + provider, imported):
            self.source.write_text(source)
            for first, tag in [(0, 'Err'), (1, 'Ok')]:
                result = request('run', path=self.source, entry='run', inputs=['hex:abcd', first, 0])
                self.assertEqual(result['observation'], dict(status='ok', result=dict(tag=tag, payload=[2])))
        with self.assertRaises(Diagnostic):
            load(self.source, source=PROBE)

    def test_imported_scalar_named_bytes_has_no_view_access(self):
        (self.root / 'value.vive').write_text('pub domain Bytes = 0..=9\n')
        source = 'import value\npub fn identity(n:value.Bytes):value.Bytes => n\n'
        self.source.write_text(source)
        original = load(self.source).api('identity')
        self.source.write_text(source + '\npub fn measure(input:bytes):word => input.len\n')
        self.assertEqual(load(self.source).api('identity'), original)
        result = request('run', path=self.source, entry='identity', inputs=[9])
        self.assertEqual(result['observation'], dict(status='ok', result=9))
        with self.assertRaises(Diagnostic):
            load(self.source, source=source + '\npub fn invalid(n:value.Bytes):word => n[0]\n')

    def test_a_resource_named_bytes_must_be_consumed(self):
        case = json.loads((HERE / 'resource-identity.json').read_text())
        source = (HERE / case['provider']).read_text() + N + '''
pub fn run():N
  if try invoke acquire(owner, code)
    if try invoke finish(owner)
      return 7
    return 8
  return N(code)?
'''
        actual = request('run', path=self.source, source=source, entry=case['entry'], inputs=[])
        self.assertEqual(actual['observation'], dict(status='ok', result=case['expected_output']))
        with self.assertRaises(Diagnostic):
            check(source.replace('if try invoke finish(owner)', 'if true'))

    def test_a_view_cannot_be_rebound_to_a_scalar_or_escalated(self):
        for source in ('pub fn run(input:bytes)\n  input = 0\n',
                       'pub fn run(input:bytes):mutbytes => input\n',
                       'pub fn run(input:bytes):word => input\n'):
            with self.subTest(source=source), self.assertRaises(Diagnostic):
                check(source)
