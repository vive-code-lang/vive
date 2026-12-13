"""A fixed Boolean argument keeps its role in an archived integer function."""
import ctypes as c
import json
import shutil
import unittest

if __name__ == "__main__":
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from surface.tests.fixtures.packages import ROOT, PackageCase, workspace
from surface.tests.native import Diagnostic, request

PACKET = ROOT / 'surface/tests/inference/package-bool-auxiliaries'
CASES = json.loads((PACKET / 'EXPECTED.json').read_text())['ordinary_contexts']


class PackageBoolAuxiliaries(PackageCase):
    def test_standalone_generic_and_explicit_calls(self):
        for program in ('explicit', 'source-scheme'):
            for case in CASES:
                with self.subTest(program=program, case=case['id']):
                    args = dict(path=PACKET / 'controls' / (program + '.vive'),
                                entry=case['source_entry'], inputs=case['inputs'])
                    if case['outer']:
                        self.assertEqual(request('run', **args)['observation']['result'], case['words'][0])
                    else:
                        with self.assertRaises(Diagnostic) as caught:
                            request('run', **args)
                        self.assertEqual(caught.exception.code, 'S_INPUT')

    def test_offline_generic_specialization(self):
        with workspace(PACKET, 'library', 'client_count', 'client_byte') as root:
            archive = root / 'bool-scheme-library.vpkg'
            self.invoke(root, 'pack', root / 'library', '--no-summaries', '-o', archive)
            shutil.rmtree(root / 'library')
            signature = self.invoke(root, 'signature', archive, '--entry', 'extrema.extreme')
            row, = signature['signatures']
            self.assertEqual(row['type_params'], ['T'])
            self.assertEqual([x['type'] for x in row['parameters']], ['T', 'T', 'bool'])
            self.assertEqual(row['success'], [{'name': 'result', 'type': 'T'}])
            native = {}
            for name in ('client_count', 'client_byte'):
                target = root / (name + '.so')
                self.invoke(root, 'build', root / name, '-o', target)
                native[name] = c.CDLL(str(target))
            for case in CASES:
                with self.subTest(case=case['id']):
                    symbol = 'vive_toggle_' + case['source_entry'].removeprefix('run_')
                    call = getattr(native[case['package']], symbol)
                    call.restype = c.c_bool
                    slots = (c.c_uint64 * 3)(123, 999, 456)
                    ok = call(*map(c.c_uint64, case['inputs']), c.byref(slots, c.sizeof(c.c_uint64)))
                    self.assertEqual(ok, case['outer'])
                    self.assertEqual(list(slots), [123, case['words'][0] if ok else 999, 456])
                    actual = self.invoke(root, 'run', root / case['package'], '--entry', case['entry'],
                                         '--inputs', *map(str, case['inputs']), expected=0 if ok else 1)
                    if ok:
                        self.assertEqual(actual, {'status': 'ok', 'result': case['words'][0]})
                    else:
                        self.assertIn('S_INPUT', actual)

    def test_archive_type_and_mode_changes_reject_the_original_client(self):
        with workspace(PACKET, 'library', 'client_count') as root:
            source = root / 'library/source.vive'
            for name, reason in (('closed-domain-aux', 'Flag'), ('aux-mode', 'edit flag'),
                                 ('result-widening', 'bool')):
                with self.subTest(name=name):
                    source.write_bytes((PACKET / 'controls' / (name + '.vive')).read_bytes())
                    self.invoke(root, 'pack', source.parent, '-o', root / 'bool-scheme-library.vpkg')
                    self.assertIn(reason, self.invoke(root, 'check', root / 'client_count', expected=1))

    def test_lexical_Bool_binder_retains_numeric_priority(self):
        with workspace(PACKET, 'library', 'client_count') as root:
            (root / 'library/source.vive').write_text('module extrema\n'
                'pub fn extreme<Bool:integer>(a b prefer_max:Bool):Bool => a\n')
            self.invoke(root, 'pack', root / 'library', '--no-summaries',
                '-o', root / 'bool-scheme-library.vpkg')
            shutil.rmtree(root / 'library')
            client = root / 'client_count/source.vive'
            client.write_text('module client\nimport bool_scheme_library.extrema as e\n'
                'pub domain Count = 0..=9\n'
                'pub fn run(a b:Count):Count => e.extreme(a,b,a)?\n'
                'pub fn run_private(a b:Count):Count => a\n')
            self.assertEqual(self.invoke(root, 'run', client.parent, '--entry', 'client.run',
                '--inputs', '2', '5'), {'status': 'ok', 'result': 2})
            client.write_text(client.read_text().replace('e.extreme(a,b,a)',
                'e.extreme(a,b,true)'))
            self.assertIn('bool', self.invoke(root, 'check', client.parent, expected=1))

    def test_Bool_cannot_select_numeric_identity_or_merge_equal_ranges(self):
        with workspace(PACKET, 'library', 'client_count') as root:
            self.invoke(root, 'pack', root / 'library', '--no-summaries', '-o', root / 'bool-scheme-library.vpkg')
            self.invoke(root, 'check', root / 'client_count')
            for name, reason in (('numeric-for-bool', 'bool'), ('bool-for-numeric', 'bool'),
                                 ('equal-range-nominals', 'Other')):
                with self.subTest(name=name):
                    (root / 'client_count/source.vive').write_bytes((PACKET / 'controls' / (name + '.vive')).read_bytes())
                    self.assertIn(reason, self.invoke(root, 'check', root / 'client_count', expected=1))


if __name__ == '__main__':
    unittest.main()
