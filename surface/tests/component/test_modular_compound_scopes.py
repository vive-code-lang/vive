"""Imported policy scopes retain canonical finalizers and exact scalar wrappers."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/modular-compound-scopes'


class ModularCompoundScopes(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def check_entries(self, treatment, directory, library):
        checked = load(PACKET / treatment / 'entry.vive', library)
        apis = json.loads((PACKET / 'API-SELECTION.json').read_text())
        for entry, literal in apis.items():
            expected = dict(literal, fingerprint=hashlib.sha256(json.dumps(
                literal, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
            with self.subTest(treatment=treatment, entry=entry):
                self.assertEqual(checked.api(entry), expected)
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, entry, calls=mode)
                    self.assertTrue(any(row.get('source') == 'worker.vive' for row in mapping))
                    target = directory / f'{treatment}-{entry}-{mode}.vive'
                    target.write_text(core)
                    self.core_admits(target)

    def test_modular_statement_controls_settle_qualified_Err_returns(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            self.check_entries('control', directory, library)

    def test_compound_module_scopes_keep_exact_APIs_and_Core(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            self.check_entries('candidate', directory, library)

    def test_default_count_and_while_routes_retain_compound_policy_fences(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'CheckedRoute.lean', PACKET,
            ROOT / 'surface/tests/resources/stack-four/library.vive'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('PASS modular route/exclusions: no Profile constructed or supplied', result.stdout)


if __name__ == '__main__':
    unittest.main()
