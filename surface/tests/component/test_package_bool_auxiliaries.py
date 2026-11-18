"""Fixed Bool auxiliaries reuse numeric template checking across artifacts."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/inference/package-bool-auxiliaries'


class PackageBoolAuxiliaries(unittest.TestCase):
    def invoke(self, root, action, package, *extra, expected=0):
        result = subprocess.run([ROOT / 'vive', 'package', action, package,
            '--cache', root / 'cache', '--cc', '/usr/bin/cc', *extra],
            env=dict(os.environ, VIVE_PACKAGE_CORE=str(ROOT / 'core/.lake/build/bin/packageCore')),
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return json.loads(result.stdout) if expected == 0 else result.stderr

    def test_zero_demand_Bool_header_and_source_absent_exact_clients(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ('library', 'client_count', 'client_byte'):
                shutil.copytree(PACKET / name, root / name)
            self.invoke(root, 'check', root / 'library')
            signature = self.invoke(root, 'signature', root / 'library', '--entry', 'extrema.extreme')
            row, = signature['signatures']
            self.assertEqual(row['type_params'], ['T'])
            self.assertEqual([x['type'] for x in row['parameters']], ['T', 'T', 'Bool'])
            self.assertEqual(row['success'], [{'name': 'result', 'type': 'T'}])
            self.invoke(root, 'pack', root / 'library', '--no-summaries', '-o', root / 'bool-scheme-library.vpkg')
            shutil.rmtree(root / 'library')
            for case in json.loads((PACKET / 'EXPECTED.json').read_text())['ordinary_contexts']:
                with self.subTest(case=case['id']):
                    actual = self.invoke(root, 'run', root / case['package'], '--entry', case['entry'],
                        '--inputs', *map(str, case['inputs']))
                    self.assertEqual(actual, {'status': 'ok' if case['outer'] else 'err',
                        'result': case['words'][0] if case['outer'] else None})

    def test_old_Bool_exclusion_is_adopted_but_other_closed_contracts_stay_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET / 'library', root / 'library')
            source = root / 'library/source.vive'
            old = ROOT / 'surface/tests/inference/package-numeric-schemes/controls/non-all-T.vive'
            source.write_bytes(old.read_bytes())
            self.invoke(root, 'check', source.parent)
            for name in ('closed-domain-aux', 'aux-mode', 'result-widening'):
                with self.subTest(name=name):
                    source.write_bytes((PACKET / 'controls' / (name + '.vive')).read_bytes())
                    self.invoke(root, 'check', source.parent, expected=1)

    def test_Bool_cannot_select_numeric_identity_or_merge_equal_ranges(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ('library', 'client_count'):
                shutil.copytree(PACKET / name, root / name)
            self.invoke(root, 'pack', root / 'library', '--no-summaries', '-o', root / 'bool-scheme-library.vpkg')
            self.invoke(root, 'check', root / 'client_count')
            for name in ('numeric-for-bool', 'bool-for-numeric', 'equal-range-nominals'):
                with self.subTest(name=name):
                    (root / 'client_count/source.vive').write_bytes((PACKET / 'controls' / (name + '.vive')).read_bytes())
                    self.invoke(root, 'check', root / 'client_count', expected=1)


if __name__ == '__main__':
    unittest.main()
