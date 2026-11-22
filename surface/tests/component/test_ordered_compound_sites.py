"""Compound match values keep the admitted complete ordered ordinary duty list."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/ordered-compound-sites'


class OrderedCompoundSites(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_three_exact_actors_keep_API_and_Core_in_both_modes(self):
        cases = json.loads((PACKET / 'CASES.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / cases['provider'], directory)
            for actor, info in cases['actors'].items():
                literal = cases['api_literals'][actor]
                expected = dict(literal, fingerprint=hashlib.sha256(json.dumps(
                    literal, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
                for treatment in ('control', 'candidate'):
                    with self.subTest(actor=actor, treatment=treatment):
                        checked = load(PACKET / info[treatment], library)
                        self.assertEqual(checked.api('run'), expected)
                        for mode in ('inline', 'shared'):
                            core, mapping = export(checked, 'run', calls=mode)
                            self.assertTrue(mapping)
                            path = directory / (actor + '-' + treatment + '-' + mode + '.vive')
                            path.write_text(core)
                            self.core_admits(path)

    def test_exact_historical_actor_files_keep_their_original_bytes_and_codes(self):
        adoption = json.loads((PACKET / 'ADOPTION.json').read_text())
        self.assertEqual(len(adoption['rows']), 2)
        for spec in adoption['rows']:
            path = ROOT / spec['file']
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), spec['sha256'])
            frozen = json.loads(path.read_text())
            if 'row' in spec:
                row = next(x for x in frozen[spec['row_field']] if x['id'] == spec['row'])
                self.assertEqual(row['expected_code'], spec['old_expected_code'])
            else:
                self.assertEqual(frozen['schema'], spec['schema'])
                self.assertEqual(frozen['expected_code'], spec['old_expected_code'])

    def test_five_owners_still_require_ordered_single_settlement(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = ROOT / 'surface/tests/resources/stack-four/library.vive'
            library = self.provider(provider, directory)
            for spec in fences['standalone_neighbors']:
                with self.subTest(case=spec['row']):
                    path = ROOT / spec['file']
                    self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), spec['sha256'])
                    frozen = json.loads(path.read_text())
                    row = next(x for x in frozen[spec['row_field']] if x['id'] == spec['row'])
                    self.assertEqual(row, spec['literal_existing_actor'])
                    load(ROOT / spec['control'], library)
                    source = path.parent / row['source']
                    if row['id'] == 'five-live-owners':
                        checked = load(source, library)
                        for mode in ('inline', 'shared'):
                            unit = directory / 'five.vive'
                            unit.write_text(export(checked, 'run4', calls=mode)[0])
                            self.core_admits(unit)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(source, library)
                    self.assertEqual(caught.exception.code, row['expected_diagnostic'])


if __name__ == '__main__':
    unittest.main()
