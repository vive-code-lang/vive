"""Research reports cannot merge checker, interpreter and runtime outcomes."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from evidence import validate

REPORT = Path(__file__).resolve().parents[2] / 'docs/research/results/bend-2-probes.json'


class BendSourceEvidence(unittest.TestCase):
    def test_all_actual_observation_planes_and_refusals(self):
        validate(json.loads(REPORT.read_text()))

    def test_wrong_results_missing_rows_and_unsupported_proof_claims_fail(self):
        for defect in ('native', 'interpreter', 'missing', 'proof', 'timeout', 'refusal'):
            data = deepcopy(json.loads(REPORT.read_text()))
            receipts = {c['label']: c for c in data['commands']}
            if defect == 'native':
                receipts['unbalanced_array-official-style-O3-run']['exit_code'] = 0
            elif defect == 'interpreter':
                data['cases'][0]['api_observation']['interpreter'] = '0'
            elif defect == 'missing':
                data['cases'].pop()
            elif defect == 'proof':
                data['proof_kernel_executed'] = True
            elif defect == 'timeout':
                receipts['scalar-js']['outcome'] = 'timeout'
            else:
                record = receipts['false_proof-check-emit']
                actual = json.loads(record['stdout'])
                actual['error'] = 'missing executable'
                record['stdout'] = json.dumps(actual)
                data['cases'][-1]['api_observation'] = actual
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)
