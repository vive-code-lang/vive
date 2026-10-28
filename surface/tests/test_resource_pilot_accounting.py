"""Failed and interrupted model work must not become free successful work."""
import importlib.util
import copy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1] / 'authoring/resource-pilot'
previous = {name: sys.modules.pop(name, None) for name in ('grader', 'provider')}
sys.path.insert(0, str(HERE))
try:
    spec = importlib.util.spec_from_file_location('resource_pilot_runner', HERE / 'run.py')
    RUN = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(RUN)
    GRADER = sys.modules['grader']
finally:
    sys.path.pop(0)
    for name, module in previous.items():
        sys.modules.pop(name, None)
        if module is not None: sys.modules[name] = module


class ResourcePilotAccounting(unittest.TestCase):
    def test_wrapper_only_release_is_an_admissible_source_shape(self):
        source = (HERE / 'controls/core-wrapper.vive').read_text()
        self.assertNotRegex(source, r'\bdrop\s+\w+')
        self.assertTrue(GRADER.shape('core', source))
        self.assertFalse(GRADER.shape('core', source.replace('call vector_drop<word>', '# omitted terminal')))

    def test_provider_mismatch_and_refusal_never_reach_language_grading(self):
        usage = dict(input_tokens=10, cache_creation_input_tokens=20,
                     cache_read_input_tokens=0, output_tokens=30)
        model = dict(inputTokens=10, cacheCreationInputTokens=20,
                     cacheReadInputTokens=0, outputTokens=30, canonicalModel='claude-opus-5-5')
        result = dict(exit_code=0, timed_out=False, provider=dict(
            usage=usage, modelUsage={'claude-opus-5-5': model}, stop_reason='end_turn', is_error=False))
        for defect in ('mixed', 'usage', 'missing', 'refusal'):
            changed = copy.deepcopy(result)
            if defect == 'mixed': changed['provider']['modelUsage']['other-model'] = dict(model)
            elif defect == 'usage': changed['provider']['usage']['output_tokens'] += 1
            elif defect == 'missing': changed['provider'].pop('modelUsage')
            else: changed['provider']['stop_reason'] = 'refusal'
            with self.subTest(defect=defect), patch.object(RUN, 'grade') as grade:
                audit, checked = RUN.check_submission(changed, {}, 'core', 'source', '/unused', '/unused')
                self.assertFalse(checked['accepted'])
                self.assertIn(checked['stage'], ('provider-error', 'provider-audit'))
                grade.assert_not_called()
        with patch.object(RUN, 'grade', return_value={'accepted': True}) as grade:
            audit, checked = RUN.check_submission(result, {}, 'core', 'source', '/unused', '/unused')
            self.assertTrue(audit['comparable'])
            self.assertTrue(checked['accepted'])
            grade.assert_called_once()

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
