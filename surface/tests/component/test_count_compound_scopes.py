"""Policy compound sites gain authority only inside an outer count body."""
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
PACKET = ROOT / 'surface/tests/resources/count-compound-scopes'


class CountCompoundScopes(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_counted_actors_preserve_exact_APIs_and_checked_Core(self):
        apis = json.loads((PACKET / 'API-SELECTION.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            for shape in ('record', 'named'):
                for treatment in ('control', 'candidate'):
                    checked = load(PACKET / f'{shape}-{treatment}.vive', library)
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

    def test_default_headers_nested_while_and_post_loop_sites_stay_denied(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'RawRouteAdopted.lean', PACKET,
            ROOT / 'surface/tests/resources/stack-four/library.vive'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('PASS count compound route: real profile only; no fabricated Profile', result.stdout)

    def test_header_control_correction_preserves_all_other_frozen_recipes(self):
        original = json.loads((PACKET / 'ROUTE-CASES.json').read_text())
        adopted = json.loads((PACKET / 'ROUTE-ADOPTION.json').read_text())
        old = {row['id']: row for row in original['rows']}
        new = {row['id']: row for row in adopted['rows']}
        self.assertEqual(set(old), set(new))
        changed = {key for key in old if old[key] != new[key]}
        self.assertEqual(changed, {'count-header', 'nested-count-header'})
        for key in changed:
            self.assertEqual(old[key]['expected_code'], new[key]['expected_code'])
            self.assertEqual(old[key]['expected_message'], new[key]['expected_message'])
        self.assertEqual((PACKET / 'RawRoute.lean').read_text().replace(
            '"ROUTE-CASES.json"', '"ROUTE-ADOPTION.json"'),
            (PACKET / 'RawRouteAdopted.lean').read_text())


if __name__ == '__main__':
    unittest.main()
