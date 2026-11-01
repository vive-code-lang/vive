"""Reject lost receipts, fabricated authority and weakened normal-route checks."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest

BASE = Path(__file__).resolve().parents[2] / 'docs/research/results/structured-word-calls/admission'
PREFIX = 'surface.tests.libraries.multi-output.admission.'


class NormalWordRuntimeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = import_module(PREFIX + 'normal_runtime_evidence')
        cls.original = cls.evidence.expand(json.loads((BASE / 'normal-runtime.json').read_text()))

    def test_complete_normal_route_preserves_original_literals(self):
        self.evidence.validate(deepcopy(self.original))

    def test_missing_receipts_cannot_be_hidden_by_summary_counts(self):
        for section in ('commands', 'providers', 'artifacts', 'runs'):
            data = deepcopy(self.original)
            data[section].pop()
            with self.subTest(section=section), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)

    def test_changed_oracle_false_diagnostic_or_weak_observer_is_rejected(self):
        for defect in ('oracle', 'native-diagnostic', 'observer', 'sanitizer', 'map', 'abi', 'provenance'):
            data = deepcopy(self.original)
            if defect == 'oracle':
                data['artifacts'][0]['cases'][0]['words'] = [999]
            elif defect == 'native-diagnostic':
                row = next(r for r in data['runs'] if r['receiver'] == 'native')
                row['observed'][0]['fault'] = None
                next(c for c in data['commands'] if c['label'] == row['subject'] + '-' + row['mode'])['stdout'] = '\n'.join(json.dumps(v) for v in row['observed']) + '\n'
            elif defect == 'observer':
                data['artifacts'][0]['observer'] = data['artifacts'][0]['observer'].replace('return 4;', 'return 0;')
            elif defect == 'sanitizer':
                next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            elif defect == 'map':
                data['artifacts'][0]['mappings']['mappings'][0]['core_line'] = 999999
            elif defect == 'abi':
                data['artifacts'][0]['program'] = data['artifacts'][0]['program'].replace('v0?:word', 'v0:word', 1)
            else:
                data['source_dirty'] = True
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)

    def test_archiving_retains_all_receipts_and_rejects_bad_pool_references(self):
        encoded = self.evidence.archive(deepcopy(self.original))
        self.assertEqual(self.evidence.expand(encoded), self.original)
        encoded['artifacts'][0]['observer_receipt'] = -1
        with self.assertRaises(AssertionError):
            self.evidence.expand(encoded)


if __name__ == '__main__':
    unittest.main()
