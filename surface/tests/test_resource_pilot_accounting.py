"""Failed and interrupted model work must not become free successful work."""
import importlib.util
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parents[1] / 'authoring/resource-pilot'
previous = sys.modules.pop('grader', None)
sys.path.insert(0, str(HERE))
try:
    spec = importlib.util.spec_from_file_location('resource_pilot_runner', HERE / 'run.py')
    RUN = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(RUN)
finally:
    sys.path.pop(0)
    sys.modules.pop('grader', None)
    if previous is not None: sys.modules['grader'] = previous


class ResourcePilotAccounting(unittest.TestCase):
    def test_all_reported_input_categories_count_once(self):
        usage = RUN.usage_counts({'usage': dict(input_tokens=100, cache_creation_input_tokens=20,
            cache_read_input_tokens=30, output_tokens=40, thinking_tokens=17)})
        self.assertEqual((usage['input'], usage['output'], usage['total']), (150, 40, 190))
        self.assertTrue(usage['complete'])

    def test_missing_usage_never_means_zero_cost(self):
        for provider in ({}, {'usage': {'output_tokens': 0}}, {'usage': dict(input_tokens=True,
            cache_creation_input_tokens=0, cache_read_input_tokens=0, output_tokens=0)}):
            usage = RUN.usage_counts(provider)
            self.assertFalse(usage['complete'])
            self.assertNotIn('total', usage)

    def test_failed_attempts_remain_in_cost_per_success(self):
        report = {'tasks': [dict(id='probe', language='surface', accepted=True, attempts=[
            dict(usage=dict(complete=True, total=50), grade=dict(accepted=False)),
            dict(usage=dict(complete=True, total=70), grade=dict(accepted=True))])]}
        counts = RUN.summary(report)['surface']
        self.assertEqual(counts['tokens_per_accepted_task'], 120)
        self.assertEqual(counts['first_pass'], 0)
        report['tasks'][0]['accepted'] = False
        counts = RUN.summary(report)['surface']
        self.assertIsNone(counts['tokens_per_accepted_task'])
        self.assertEqual(counts['known_provider_tokens'], 120)
        report['tasks'][0]['accepted'] = True
        report['tasks'][0]['attempts'].append(dict(usage=dict(complete=False)))
        self.assertIsNone(RUN.summary(report)['surface']['tokens_per_accepted_task'])

    def test_repairs_receive_prior_text_and_literal_feedback(self):
        task = dict(id='probe', surface_entry='run', inputs=['seed', 'capacity'], contract='Exact task contract.')
        attempts = [dict(response='prior source', model_feedback='literal diagnostic')]
        prompt = RUN.prompt_for(task, 'core', attempts)
        self.assertIn('Exact task contract.', prompt)
        self.assertIn('Previous submission 1:\nprior source', prompt)
        self.assertIn('Checker feedback 1:\nliteral diagnostic', prompt)
        self.assertIn('proc vector_push<T> in vec:Vector<T> item:T ok vec err vec item', prompt)


if __name__ == '__main__':
    unittest.main()
