"""Retained writeback evidence must still match every frozen observation."""
from copy import deepcopy
import json
from pathlib import Path
import unittest
from libraries.writeback.evidence import validate

REPORT = Path(__file__).resolve().parents[2] / 'docs/spec/results/surface-writeback.json'


class WritebackEvidence(unittest.TestCase):
    def records(self):
        data = json.loads(REPORT.read_text())
        self.assertEqual(set(data['records']), {'clang', 'gcc'})
        return data['records'].values()

    def test_complete_reference_native_and_core_controls(self):
        for record in self.records():
            validate(record)

    def test_changed_observation_or_missing_profile_rejects(self):
        original = next(iter(self.records()))
        for mutation in ('reference', 'native', 'duplicate', 'missing', 'witness'):
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                record = deepcopy(original)
                row = record['observations'][0]
                if mutation == 'reference': row['reference'][0]['words'][1] = 7
                elif mutation == 'native': row['native']['O2'][0]['inputs'][0] = 7
                elif mutation == 'duplicate': record['observations'][1] = deepcopy(row)
                elif mutation == 'missing': row['native'].pop('sanitized')
                else: record['core_witness']['native']['O0'][0]['words'][1] = 1
                validate(record)

    def test_fake_mutation_detection_or_wrong_refusal_rejects(self):
        original = next(iter(self.records()))
        for mutation in ('not-admitted', 'no-writeback', 'wrong-refusal'):
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                record = deepcopy(original)
                if mutation == 'not-admitted': record['controls'][0]['admitted'] = False
                elif mutation == 'no-writeback': record['controls'][0]['observed'][0]['words'][1] = 1
                else: record['controls'][1]['diagnostic'] = 'alias-writing-inputs.vive: syntax error'
                validate(record)


if __name__ == '__main__':
    unittest.main()
