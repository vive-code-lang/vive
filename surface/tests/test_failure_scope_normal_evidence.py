"""Normal CLI receipts cannot be replaced by historical experiment results."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

runtime = importlib.import_module('surface.tests.resources.failure-scope.evidence')
loader = importlib.import_module('surface.tests.resources.failure-scope.loader_evidence')
REPORTS = Path(__file__).resolve().parents[2] / 'docs/spec/results/failure-scopes'


class NormalFailureScopeEvidence(unittest.TestCase):
    def test_full_public_routes_and_independent_histories(self):
        loader.validate_normal(json.loads((REPORTS/'tools.json').read_text()))
        for name in ('original', 'neighbors'):
            with self.subTest(suite=name):
                runtime.validate_normal(json.loads((REPORTS/(name+'.json')).read_text()))

    def test_wrong_route_or_missing_observation_cannot_claim_normal_qualification(self):
        for defect in ('route', 'missing', 'private'):
            data = json.loads((REPORTS/'neighbors.json').read_text())
            if defect == 'route':
                row = next(c for c in data['commands'] if c['label'].endswith('-emit'))
                row['argv'][0] = '$VIVE_ROOT/surface/tests/resources/failure-scope/emit.py'
            elif defect == 'missing':
                data['runs'].pop()
            else:
                data['public_admission'] = False
            with self.subTest(defect=defect), self.assertRaises(AssertionError):
                runtime.validate_normal(data)

    def test_context_mismatch_and_retained_owner_mask_cannot_pass(self):
        for defect in ('context', 'mask', 'missing'):
            data = deepcopy(json.loads((REPORTS/'tools.json').read_text()))
            if defect == 'context':
                row = next(c for c in data['commands'] if c['label'].endswith('-context-source'))
                value = json.loads(row['stdout']); value['public_admission'] = False
                row['stdout'] = json.dumps(value)
            elif defect == 'mask':
                row = next(c for c in data['commands'] if c['label'] == 'snapshot-retaining-declarations')
                value = json.loads(row['stdout'])
                next(p for p in value['procedures'] if p['name'] == 'close_choice')['formals'][0]['err'] = False
                row['stdout'] = json.dumps(value)
            else:
                data['commands'].pop()
            with self.subTest(defect=defect), self.assertRaises(AssertionError):
                loader.validate_normal(data)

    def test_closed_and_normal_formats_remain_distinct(self):
        normal = json.loads((REPORTS/'neighbors.json').read_text())
        with self.assertRaises(AssertionError):
            runtime.validate_admission(normal)
        normal = json.loads((REPORTS/'tools.json').read_text())
        with self.assertRaises(AssertionError):
            loader.validate(normal)
