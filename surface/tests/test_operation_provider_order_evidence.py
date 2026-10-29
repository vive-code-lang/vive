"""Fresh emission must preserve values; stale type-correct emission is a control."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.nested.source.integration.provider_order_evidence import validate


class OperationProviderOrderEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[2] / 'docs/spec/results/surface-provider-order.json'
        cls.record = json.loads(path.read_text())

    def test_five_actual_profiles_and_private_issuer_refusals(self):
        validate(self.record)

    def test_missing_queries_wrong_values_and_stale_relabeling_are_detected(self):
        for mutation in ('query', 'scope', 'values', 'refusal-output', 'stale-origin', 'private', 'public', 'missing-run'):
            bad = deepcopy(self.record)
            if mutation == 'query':
                bad['commands'] = [r for r in bad['commands'] if r['label'] != 'refreshed-query']
            elif mutation == 'scope':
                next(r for r in bad['commands'] if r['label'] == 'before-query')['argv'].append('--within')
            elif mutation == 'values':
                bad['observations']['stale-unit-clang_O2']['words'] = [7, 11]
            elif mutation == 'refusal-output':
                bad['observations']['initial-refused-sanitized']['words'] = [0, 0]
            elif mutation == 'stale-origin':
                bad['variants'][1]['emission_origin'] = 'stale-unit'
            elif mutation == 'private':
                bad['private_refusals'].pop()
            elif mutation == 'public':
                bad['public_admission'] = True
            else:
                del bad['observations']['child-refused-sanitized']
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(bad)


if __name__ == '__main__':
    unittest.main()
