"""Imported policy scopes retain canonical finalizers and exact scalar wrappers."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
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

    def test_compound_module_policy_gate_remains_until_qualified(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            with self.assertRaises(Diagnostic) as caught:
                load(PACKET / 'candidate/entry.vive', library)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
            self.assertIn('record match sites require ordinary policy-free local owners', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
