"""Unique exact arm anchors preserve normal matching and nominal boundaries."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/match-result-inference'
CASES = json.loads((PACKET / 'CASES.json').read_text())
POSITIVES = json.loads((PACKET / 'POSITIVES.json').read_text())
FENCES = json.loads((PACKET / 'FENCES.json').read_text())


class MatchResultInference(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits
    provider = previous.UnchangedScalarMatch.provider

    def check_entry(self, checked, entry, api, directory, label):
        fingerprint = hashlib.sha256(json.dumps(
            api, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        self.assertEqual(checked.api(entry), dict(api, fingerprint=fingerprint))
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, entry, calls=mode)
            self.assertTrue(mapping)
            path = directory / (label + '-' + entry + '-' + mode + '.vive')
            path.write_text(core)
            self.core_admits(path)

    def test_record_annotation_only_variants_keep_selected_APIs_and_Core(self):
        selected = json.loads((PACKET / 'API-SELECTION.json').read_text())['entries']
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            library = self.provider(ROOT / CASES['provider'], directory)
            for treatment, filename in CASES['treatments'].items():
                checked = load(PACKET / filename, library)
                for entry, api in selected.items():
                    with self.subTest(treatment=treatment, entry=entry):
                        self.check_entry(checked, entry, api, directory, treatment)

    def test_payload_shadow_helper_nested_order_and_Bool_anchors_keep_Core(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            for row in POSITIVES['rows']:
                for treatment in ('control', 'candidate'):
                    with self.subTest(case=row['id'], treatment=treatment):
                        path = directory / (row['id'] + '-' + treatment + '.vive')
                        checked = load(path, source=row[treatment])
                        self.check_entry(checked, 'run', row['api_literal'], directory,
                                         row['id'] + '-' + treatment)

    def test_valid_controls_precede_ambiguity_conflict_constant_and_scope_refusals(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            for row in FENCES['rows']:
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    load(path, source=row['control'])
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, source=row['candidate'])
                    self.assertEqual(caught.exception.code, row['expected_code'])
                    self.assertNotEqual(caught.exception.code, 'S_SYNTAX')

    def test_generic_calls_do_not_supply_a_ground_anchor(self):
        control = '''module generic_anchor;
        pub domain Gate=0..1;
        pub domain Out=0..99;
        domain N=2..9;
        domain Code=0..0;
        identity[T](value:T)->T { return value; }
        probe(gate:Gate)->Result[N,Code] {
          if gate==0 { return Ok(2); }
          return Err(0);
        }
        pub run(gate:Gate)->Out {
          picked:N := match probe(gate) {
            Ok(value) => identity(value);
            Err(error) => identity(3);
          };
          return Out(picked);
        }
        '''
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'generic-anchor.vive'
            load(path, source=control)
            with self.assertRaises(Diagnostic) as caught:
                load(path, source=control.replace('picked:N :=', 'picked :='))
            self.assertEqual(caught.exception.code, 'S_INFERENCE')


if __name__ == '__main__':
    unittest.main()
