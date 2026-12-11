"""Reject lost receipts, fabricated authority and weakened normal-route checks."""
from importlib import import_module
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence.word_reports import edit_command, edit_row, weaken_sanitizer

BASE = Path(__file__).resolve().parents[3] / 'docs/research/results/structured-word-calls/admission'
PREFIX = 'surface.tests.libraries.multi-output.admission.'


class NormalWordRuntimeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = import_module(PREFIX + 'normal_runtime_evidence')
        cls.original = cls.evidence.receipts.view(json.loads((BASE / 'normal-runtime.json').read_text()))

    def test_complete_normal_route_preserves_original_literals(self):
        self.evidence.validate(self.original)

    def test_missing_receipts_cannot_be_hidden_by_summary_counts(self):
        for section in ('commands', 'providers', 'artifacts', 'runs'):
            data = {**self.original, section: self.original[section][:-1]}
            with self.subTest(section=section), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)

    def test_changed_oracle_false_diagnostic_or_weak_observer_is_rejected(self):
        for defect in ('oracle', 'native-diagnostic', 'observer', 'sanitizer', 'map', 'abi', 'provenance'):
            data = dict(self.original)
            if defect == 'oracle':
                edit_row(data, 'artifacts')['cases'][0]['words'] = [999]
            elif defect == 'native-diagnostic':
                row = edit_row(data, 'runs', lambda r: r['receiver'] == 'native')
                row['observed'][0]['fault'] = None
                command = edit_command(data, row['subject'] + '-' + row['mode'])
                command['stdout'] = '\n'.join(json.dumps(v) for v in row['observed']) + '\n'
            elif defect == 'observer':
                row = edit_row(data, 'artifacts')
                row['observer'] = row['observer'].replace('return 4;', 'return 0;')
            elif defect == 'sanitizer':
                weaken_sanitizer(data)
            elif defect == 'map':
                edit_row(data, 'artifacts')['mappings']['mappings'][0]['core_line'] = 999999
            elif defect == 'abi':
                row = edit_row(data, 'artifacts')
                row['program'] = row['program'].replace('v0?:word', 'v0:word', 1)
            else:
                data['source_dirty'] = True
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)

    def test_archiving_retains_all_receipts_and_rejects_bad_pool_references(self):
        encoded = self.evidence.archive(self.original)
        self.assertEqual(self.evidence.expand(encoded), self.original)
        encoded['artifacts'][0]['observer_receipt'] = -1
        with self.assertRaises(AssertionError):
            self.evidence.expand(encoded)


if __name__ == '__main__':
    unittest.main()
