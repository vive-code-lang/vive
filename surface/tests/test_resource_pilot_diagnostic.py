"""Retained failures, model changes and physical observations stay auditable."""
import copy
import importlib.util
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / 'surface/authoring/resource-pilot'
names = ('grader', 'retain', 'provider', 'cohort')
saved = {name: sys.modules.pop(name, None) for name in names}
sys.path.insert(0, str(HERE))
try:
    spec = importlib.util.spec_from_file_location('resource_diagnostic', HERE / 'cohort.py')
    COHORT = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(COHORT)
    spec = importlib.util.spec_from_file_location('resource_stopped', HERE / 'stopped.py')
    STOPPED = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(STOPPED)
finally:
    sys.path.pop(0)
    for name in names:
        sys.modules.pop(name, None)
        if saved[name] is not None: sys.modules[name] = saved[name]


class ResourcePilotDiagnostic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = COHORT.expand(json.loads((ROOT / 'docs/spec/results/surface-resource-agent-diagnostic.json').read_text()))

    def test_actual_diagnostic_recounts_and_discloses_mixed_models(self):
        COHORT.validate(self.data, counts=True)
        mixed = [r for r in self.data['provider_audit'] if not r['single_requested_model']]
        self.assertEqual([(r['task'], r['language'], r['attempt']) for r in mixed],
                         [('probe', 'core', 1), ('larger_roundtrip', 'core', 1)])
        self.assertTrue(all(r['differences'] and not r['comparable'] for r in mixed))
        self.assertEqual(sum(r['per_model_total'] for r in self.data['provider_audit']
                             if r['language'] == 'core'), 117606)

    def test_removing_a_failed_attempt_cannot_preserve_a_valid_report(self):
        data = copy.deepcopy(self.data)
        data['cohort']['tasks'][0]['attempts'].pop(0)
        with self.assertRaises(AssertionError): COHORT.validate(data)

    def test_changed_runtime_rows_and_missing_native_commands_refuse(self):
        for mutation in ('row', 'command', 'sanitizer'):
            data = copy.deepcopy(self.data)
            grade = data['cohort']['tasks'][0]['attempts'][-1]['grade']
            if mutation == 'row': grade['observations']['inline-clang_O0'][0]['live_blocks'] = 99
            elif mutation == 'command': grade['commands'] = [c for c in grade['commands'] if c['label'] != 'inline-clang_O0-cc']
            else: next(c for c in grade['commands'] if c['label'] == 'inline-sanitized')['stderr'] = 'runtime error'
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError): COHORT.validate(data)

    def test_source_review_and_model_disclosures_are_required(self):
        for mutation in ('review', 'disclosure', 'identity', 'accounting'):
            data = copy.deepcopy(self.data)
            if mutation == 'review': data['manual_review']['accepted'].pop()
            elif mutation == 'disclosure': data['disclosures'] = [d for d in data['disclosures'] if d['id'] != 'mixed-model-usage']
            elif mutation == 'identity': data['controlled_single_model_comparison'] = True
            else: data['provider_audit'][0]['top_level_total'] += 1
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)): COHORT.validate(data)

    def test_incomplete_or_conflicting_usage_is_not_comparable(self):
        provider = copy.deepcopy(self.data['cohort']['tasks'][0]['attempts'][0]['provider'])
        self.assertTrue(COHORT.audit(provider)['comparable'])
        provider['modelUsage']['claude-opus-5-5']['outputTokens'] += 1
        self.assertFalse(COHORT.audit(provider)['comparable'])
        provider['modelUsage']['claude-opus-5-5'].pop('inputTokens')
        audit = COHORT.audit(provider)
        self.assertFalse(audit['accounting_complete'])
        self.assertIsNone(audit['per_model_total'])


class ResourcePilotStopped(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = COHORT.expand(json.loads((ROOT / 'docs/spec/results/surface-resource-agent-stopped-v2.json').read_text()))

    def test_refused_request_retains_cost_without_language_grade(self):
        STOPPED.validate(self.data, counts=True)
        self.assertEqual(self.data['provider_tokens'], 12303)
        self.assertIsNone(self.data['comparison_ratio'])

    def test_false_success_free_failure_and_hidden_retry_refuse(self):
        for mutation in ('grade', 'zero', 'retry', 'success', 'ratio', 'provider'):
            data = copy.deepcopy(self.data)
            task = data['cohort']['tasks'][0]
            if mutation == 'grade': task['attempts'][0]['grade']['accepted'] = True
            elif mutation == 'zero': data['provider_tokens'] = 0
            elif mutation == 'retry': task['attempts'].append(copy.deepcopy(task['attempts'][0]))
            elif mutation == 'success': data['cohort']['status'] = 'complete'
            elif mutation == 'ratio': data['comparison_ratio'] = 0
            else: task['attempts'][0]['provider']['stop_reason'] = 'end_turn'
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                STOPPED.validate(data)


if __name__ == '__main__':
    unittest.main()
