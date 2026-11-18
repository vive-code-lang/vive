"""Closed tagged vectors preserve exact ordinary-owner match-site authority."""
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

    def test_raw_analysis_and_mapping_only_shapes_do_not_authorize_a_site(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'Unchecked.lean'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('raw outcome ownership and mapping-only contexts reject', result.stdout)


if __name__ == '__main__':
    unittest.main()
