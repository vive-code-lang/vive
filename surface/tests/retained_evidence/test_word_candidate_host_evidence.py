"""Reject lost receipts, fabricated authority and weakened normal-route checks."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest

BASE = Path(__file__).resolve().parents[3] / 'docs/research/results/structured-word-calls/admission'
PREFIX = 'surface.tests.libraries.multi-output.admission.'


class NormalWordHostEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = import_module(PREFIX + 'candidate_host_evidence')
        cls.original = json.loads((BASE / 'candidate-host.json').read_text())

    def test_exact_grants_and_no_reference_foreign_execution(self):
        self.evidence.validate(deepcopy(self.original))

    def test_missing_receipts_wrong_grant_or_false_native_diagnostics(self):
        for defect in ('commands', 'cases', 'artifacts', 'grant', 'reference', 'diagnostic'):
            data = deepcopy(self.original)
            if defect in ('commands', 'cases', 'artifacts'):
                data[defect].pop()
            elif defect == 'grant':
                command = next(c for c in data['commands'] if '--trust-foreign-module' in c['argv'] and c['exit_code'] == 0)
                command['argv'][-1] = command['argv'][-1].replace('/foreign.vive', '/source.vive')
            elif defect == 'reference':
                next(c for c in data['commands'] if c['label'].endswith('-reference-foreign'))['exit_code'] = 0
            else:
                data['artifacts'][0]['native'][0]['observed'][0]['fault'] = None
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)

    def test_weakened_sanitizer_changed_calls_or_published_trap_output(self):
        for defect in ('sanitizer', 'host-call', 'payload'):
            data = deepcopy(self.original)
            if defect == 'sanitizer':
                next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            else:
                observation = next(v for v in data['artifacts'][0]['native'][0]['observed'] if not v['ok'])
                observation['host_calls' if defect == 'host-call' else 'words'] = 7 if defect == 'host-call' else [1, 2, 3]
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
