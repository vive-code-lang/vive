"""Reject missing work or optimistic summaries in the retained cost record."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[3]
validate = runpy.run_path(str(ROOT/'surface/authoring/provider-edits/validate.py'))['validate']


class ProviderEditCostEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT/'docs/research/results/provider-bound-edits/costs.json').read_text())

    def test_retained_complete_record_recomputes(self):
        validate(self.record)

    def test_matched_modes_recompute_and_reject_missing_work(self):
        matched = json.loads((ROOT/'docs/research/results/provider-bound-edits/rechecks/recheck-matched.json').read_text())
        validate(matched)
        for mutation in ('query', 'sample', 'reply_equality'):
            changed = deepcopy(matched)
            if mutation == 'query':
                row = next(r for r in changed['samples'] if r['id'] == 'ticket-sources')
                row['editor_phases']['captures'][1]['kind'] = 'checked'
            elif mutation == 'sample': changed['samples'].pop()
            else: changed['recheck_public_replies_and_context_equal'] = False
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                validate(changed)

    def test_compiled_workflow_preserves_engine_and_complete_accounting(self):
        data = json.loads((ROOT/'docs/research/results/provider-bound-edits/compiled/compiled-matched.json').read_text())
        validate(data)
        for mutation in ('engine', 'missing_query', 'hidden_context'):
            changed = deepcopy(data)
            row = next(r for r in changed['samples'] if r['id'] == 'ticket-compiled')
            if mutation == 'engine': row['editor_phases']['captures'][1]['engine'] = 'interpreted'
            elif mutation == 'missing_query': row['editor_phases']['captures'].pop()
            else: changed['payloads']['file-compiled']['parts']['foreign_test_adapter'] = []
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                validate(changed)

    def test_missing_or_reordered_observations_refuse(self):
        for field in ('samples', 'preflight'):
            for mutation in ('missing', 'reordered'):
                data = deepcopy(self.record)
                if mutation == 'missing': data[field].pop()
                else: data[field][0], data[field][1] = data[field][1], data[field][0]
                with self.subTest(field=field, mutation=mutation), self.assertRaises(AssertionError):
                    validate(data)

    def test_hidden_query_context_and_optimistic_timing_refuse(self):
        for mutation in ('capture', 'source', 'replies', 'summary', 'failure'):
            data = deepcopy(self.record)
            if mutation == 'capture': data['samples'][0]['editor_phases']['captures'].pop()
            elif mutation == 'source': data['payloads']['ticket']['parts']['provider_source'].pop()
            elif mutation == 'replies': data['payloads']['file']['parts']['replies'].pop()
            elif mutation == 'summary': data['summary']['ticket']['elapsed_ns'] //= 2
            else: data['samples'][0]['stages'][1]['exit_code'] = 65
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                validate(data)


if __name__ == '__main__': unittest.main()
