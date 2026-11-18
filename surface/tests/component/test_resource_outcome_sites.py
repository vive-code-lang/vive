"""Closed tagged vectors preserve exact ordinary-owner match-site authority."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/outcome-match-sites'


class ResourceOutcomeSites(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_both_exact_actors_keep_API_and_checked_Core_in_both_modes(self):
        cases = json.loads((PACKET / 'CASES.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / cases['provider'], directory)
            for actor in ('result', 'named'):
                literal = cases['api_literals'][actor]
                expected = dict(literal, fingerprint=hashlib.sha256(json.dumps(
                    literal, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
                for treatment in ('control', 'candidate'):
                    with self.subTest(actor=actor, treatment=treatment):
                        checked = load(PACKET / (actor + '-' + treatment + '.vive'), library)
                        self.assertEqual(checked.api('run'), expected)
                        for mode in ('inline', 'shared'):
                            core, mapping = export(checked, 'run', calls=mode)
                            self.assertTrue(mapping)
                            path = directory / (actor + '-' + treatment + '-' + mode + '.vive')
                            path.write_text(core)
                            self.core_admits(path)

    def test_two_owner_outcome_site_adopts_its_exact_historical_control(self):
        spec = json.loads((PACKET / 'TWO-OWNER.json').read_text())
        rows = json.loads((ROOT / spec['base_fixture']).read_text())['rows']
        text = next(row[spec['control_field']] for row in rows if row['id'] == spec['base_row'])
        self.assertEqual(text.count(spec['insert_before']), 1)
        text = text.replace(spec['insert_before'], spec['declaration'] + spec['insert_before'], 1)
        self.assertGreaterEqual(text.count(spec['original_site']), spec['replace_count'])
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            path = directory / 'two-owner.vive'
            load(path, library, source=text)
            candidate = text.replace(spec['original_site'], spec['replacement_site'], spec['replace_count'])
            checked = load(path, library, source=candidate)
            for mode in ('inline', 'shared'):
                core, _ = export(checked, 'run2', calls=mode)
                target = directory / ('adopted-outcome-' + mode + '.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_raw_analysis_and_mapping_only_shapes_do_not_authorize_a_site(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'Unchecked.lean'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('raw outcome ownership and mapping-only contexts reject', result.stdout)


if __name__ == '__main__':
    unittest.main()
