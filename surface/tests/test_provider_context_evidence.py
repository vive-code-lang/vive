"""Detect missing behavior context and optimistic selected-reply accounting."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[2]
validate = runpy.run_path(str(ROOT/'surface/authoring/provider-edits/context_validate.py'))['validate']


class ProviderContextEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT/'docs/research/results/provider-bound-edits/selected-context.json').read_text())

    def test_actual_exchanges_and_disclosed_sources_recompute(self):
        validate(self.data)

    def test_missing_cases_queries_sources_and_inflated_claims_refuse(self):
        for mutation in ('case', 'query', 'provider', 'adapter', 'count', 'body', 'boundary', 'validation'):
            data = deepcopy(self.data); case = data['cases'][-1]
            if mutation == 'case': data['cases'].pop()
            elif mutation == 'query': case['captures_per_inspection'] = 1
            elif mutation == 'provider': case['provider_sources'] = {}
            elif mutation == 'adapter': case['foreign_test_adapter'] = ''
            elif mutation == 'count': case['counts']['cl100k_base']['selected_with_full_provider'] //= 2
            else:
                reply = json.loads(case['payloads']['selected']['reply'])
                if mutation == 'body': reply['context']['functions'][reply['entry']]['body'] = '{}'
                elif mutation == 'boundary': reply['context']['boundaries']['custody'] = 'proven'
                else: reply['validation'] = 'surface-check-failed'
                case['payloads']['selected']['reply'] = json.dumps(reply)
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__': unittest.main()
