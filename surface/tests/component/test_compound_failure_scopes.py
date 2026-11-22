"""Compound expressions preserve ownership and public return contracts."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/compound-failure-scopes'


class CompoundFailureScopes(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_exact_policy_actors_preserve_selected_APIs_and_Core(self):
        cases = json.loads((PACKET / 'CASES.json').read_text())
        apis = json.loads((PACKET / 'API-SELECTION.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / cases['provider'], directory)
            for shape, files in cases['treatments'].items():
                for treatment, filename in files.items():
                    checked = load(PACKET / filename, library)
                    for entry, literal in apis[shape].items():
                        expected = dict(literal, fingerprint=hashlib.sha256(json.dumps(
                            literal, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
                        with self.subTest(shape=shape, treatment=treatment, entry=entry):
                            self.assertEqual(checked.api(entry), expected)
                            for mode in ('inline', 'shared'):
                                core, mapping = export(checked, entry, calls=mode)
                                self.assertTrue(mapping)
                                target = directory / f'{shape}-{treatment}-{entry}-{mode}.vive'
                                target.write_text(core)
                                self.core_admits(target)

    def test_only_exact_historical_keep_rows_are_adopted(self):
        adoptions = json.loads((PACKET / 'ADOPTION.json').read_text())['rows']
        self.assertEqual({r['original_row'] for r in adoptions},
                         {'resource-graph-compound-join', 'resource-graph-outcome-result'})
        for item in adoptions:
            original = json.loads((ROOT / item['source_file']).read_text())
            row = next(r for r in original['rows'] if r['id'] == item['original_row'])
            self.assertEqual(row, item['exact_original_row'])
            self.assertEqual(row['expected_code'], item['original_status_preserved'])


if __name__ == '__main__':
    unittest.main()
