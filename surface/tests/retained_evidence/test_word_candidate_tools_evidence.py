"""Reject lost receipts, fabricated authority and weakened normal-route checks."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest

BASE = Path(__file__).resolve().parents[3] / 'docs/research/results/structured-word-calls/admission'
PREFIX = 'surface.tests.libraries.multi-output.admission.'


class NormalWordToolsEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = import_module(PREFIX + 'candidate_tool_evidence')
        cls.original = json.loads((BASE / 'candidate-tools.json').read_text())

    def test_actual_normal_routes_and_dependency_revisions(self):
        self.evidence.validate(deepcopy(self.original))

    def test_missing_receipts_changed_source_or_false_admission(self):
        for defect in ('commands', 'cases', 'artifacts', 'source', 'mode', 'admission'):
            data = deepcopy(self.original)
            if defect in ('commands', 'cases', 'artifacts'):
                data[defect].pop()
            elif defect == 'admission':
                data['qualified_release'] = True
            else:
                row = next(r for r in data['cases'] if r['id'] != 'public-tools')
                row['source_after' if defect == 'source' else 'source_mode_after'] = 'changed' if defect == 'source' else 0o600
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)

    def test_stale_token_refusal_and_immutable_api_are_independent(self):
        for defect in ('refusal', 'revision', 'api', 'publication'):
            data = deepcopy(self.original)
            row = next(r for r in data['cases'] if r.get('kind') == 'append-restore-mtime')
            prefix = row['order'] + '-' + row['id']
            if defect == 'publication':
                row['absent_products'] = []
            elif defect == 'refusal':
                row['refusal']['code'] = 'E_OTHER'
                next(r for r in data['commands'] if r['label'] == prefix + '-refuse')['stderr'] = json.dumps(row['refusal'])
            else:
                reply = row['after' if defect == 'revision' else 'after_api']
                reply['revision' if defect == 'revision' else 'fingerprint'] = row['before']['revision'] if defect == 'revision' else '0' * 64
                next(r for r in data['commands'] if r['label'] == prefix + '-fresh-' + ('inspect' if defect == 'revision' else 'api'))['stdout'] = json.dumps(reply)
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                self.evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
