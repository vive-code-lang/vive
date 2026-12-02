"""Closed record expression joins preserve nominal layouts and scalar exports."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/record-match-value'
CASES = json.loads((PACKET / 'CASES.json').read_text())
FENCES = json.loads((PACKET / 'FENCES.json').read_text())


class RecordMatchValue(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits
    provider = previous.UnchangedScalarMatch.provider

    def test_frozen_controls_and_candidates_preserve_entry_APIs_and_Core(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            library = self.provider(ROOT / CASES['provider'], directory)
            for treatment, filename in CASES['treatments'].items():
                checked = load(PACKET / filename, library)
                for entry in CASES['arities']:
                    api = json.loads((PACKET / 'API-SELECTION.json').read_text())['entries'][entry]
                    fingerprint = hashlib.sha256(json.dumps(
                        api, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                    with self.subTest(treatment=treatment, entry=entry):
                        self.assertEqual(checked.api(entry), dict(api, fingerprint=fingerprint))
                        for mode in ('inline', 'shared'):
                            core, mapping = export(checked, entry, calls=mode)
                            self.assertTrue(mapping)
                            path = directory / f'{treatment}-{entry}-{mode}.vive'
                            path.write_text(core)
                            self.core_admits(path)

    def test_frozen_controls_precede_specific_nominal_scope_and_authority_refusals(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            providers = {}
            for row in FENCES['rows']:
                library = None
                if row.get('provider'):
                    path = ROOT / row['provider']
                    if path not in providers:
                        providers[path] = self.provider(path, directory)
                    library = providers[path]
                path = directory / (row['id'] + '.vive')
                with self.subTest(case=row['id']):
                    load(path, library, source=row['control'])
                    if row['id'] == 'preserved-copyable-Result-result':
                        adoption = json.loads((ROOT / 'surface/tests/outcome-match-value/ADOPTION.json').read_text())
                        item = next(r for r in adoption['rows'] if r['id'] == row['id'])
                        self.assertEqual(item['historical_code'], row['expected_code'])
                        self.assertIsNone(item['current_code'])
                        load(path, library, source=row['candidate'])
                        continue
                    if row['id'] == 'missing-result-context':
                        adoption = json.loads((ROOT / 'surface/tests/match-result-inference/ADOPTION.json').read_text())
                        self.assertEqual([r['id'] for r in adoption['rows']], [row['id']])
                        self.assertEqual(adoption['rows'][0]['historical_code'], row['expected_code'])
                        self.assertIsNone(adoption['rows'][0]['current_code'])
                        checked = load(path, library, source=row['candidate'])
                        for mode in ('inline', 'shared'):
                            core, mapping = export(checked, 'run', calls=mode)
                            self.assertTrue(mapping)
                            emitted = directory / ('adopted-record-context-' + mode + '.vive')
                            emitted.write_text(core)
                            self.core_admits(emitted)
                        continue
                    if row['id'] == 'resource-graph-compound-join':
                        # S027 adopts this exact historical keep actor.
                        checked = load(path, library, source=row['candidate'])
                        for mode in ('inline', 'shared'):
                            core, _ = export(checked, 'run', calls=mode)
                            emitted = directory / ('adopted-keep-record-' + mode + '.vive')
                            emitted.write_text(core)
                            self.core_admits(emitted)
                        continue
                    if row['id'] in {'preserved-readonly-byte-view', 'preserved-task-context'}:
                        load(path, library, source=row['candidate'])
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=row['candidate'])
                    self.assertEqual(caught.exception.code, row['expected_code'])
                    self.assertNotEqual(caught.exception.code, 'S_SYNTAX')

    def test_record_payload_can_select_scalar_without_compound_return_ABI(self):
        source = '''module record_scalar;
        pub domain Gate=0..1;
        pub domain Positive=2..9;
        domain Code=0..0;
        record Pair { left:Positive; right:Positive; }
        probe(gate:Gate)->Result[Pair,Code] {
          if gate==0 { return Ok(Pair(2,9)); }
          return Err(0);
        }
        pub run(gate:Gate)->Positive {
          picked:Positive := match probe(gate) {
            Ok(pair) => pair.right;
            Err(error) => 7;
          };
          return picked;
        }
        '''
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            checked = load(directory / 'record-scalar.vive', source=source)
            self.assertEqual(checked.api('run')['functions']['run'],
                             {'parameters': [['gate', 'Gate']], 'result': 'Positive'})
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                path = directory / (mode + '.vive')
                path.write_text(core)
                self.core_admits(path)


if __name__ == '__main__':
    unittest.main()
