import importlib.util
import copy
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[2] / 'authoring/agent-pilot'


def load_runner():
    # This harness has standalone script imports; isolate them from other test oracles.
    names = ('oracles', 'grader')
    saved = {name:sys.modules.pop(name, None) for name in names}
    original_path = sys.path[:]
    try:
        sys.path.insert(0,str(HERE))
        spec = importlib.util.spec_from_file_location('agent_pilot_run', HERE/'run.py')
        module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
        return module
    finally:
        sys.path[:] = original_path
        for name in names:
            sys.modules.pop(name,None)
            if saved[name] is not None: sys.modules[name] = saved[name]


class AgentPilotAccounting(unittest.TestCase):
    def test_repair_seed_and_feedback_are_actual_counted_context(self):
        run = load_runner()
        seed = dict(source='broken initial source',model_feedback='independent mismatch')
        text = run.prompt('primer',dict(id='test',contract='original contract'),[],seed)
        self.assertIn(seed['source'],text)
        self.assertIn(seed['model_feedback'],text)
        self.assertIn('original contract',text)
        feedback,truncated = run.feedback_text(str(run.ROOT/'scratch')+' '+('x'*4000),run.ROOT/'scratch')
        self.assertTrue(truncated)
        self.assertTrue(feedback.startswith('$WORK '))
        self.assertNotIn(str(run.ROOT),feedback)

    def test_cache_and_thinking_are_neither_omitted_nor_double_counted(self):
        run = load_runner()
        result = dict(usage=dict(input_tokens=2,cache_creation_input_tokens=100,
            cache_read_input_tokens=50,output_tokens=80,output_tokens_details=dict(thinking_tokens=70)),
            modelUsage={'same-model':dict(inputTokens=2,outputTokens=80)})
        self.assertEqual(run.usage_counts(result)['total'],232)
        for field in ('input_tokens','cache_creation_input_tokens','cache_read_input_tokens','output_tokens'):
            copy = dict(usage=result['usage'].copy()); copy['usage'].pop(field)
            self.assertFalse(run.usage_counts(copy)['complete'])
        self.assertFalse(run.usage_counts({})['complete'])

    def test_failed_attempts_remain_in_cost_per_success(self):
        run = load_runner()
        attempt = dict(usage=dict(complete=True,total=100),visible_tokens={'cl100k_base':10},grade=dict(accepted=False))
        accepted = dict(usage=dict(complete=True,total=200),visible_tokens={'cl100k_base':20},grade=dict(accepted=True))
        report = dict(tokenizers=['cl100k_base'],tasks=[dict(id='triangle',language='surface',
            accepted=True,attempts=[attempt,accepted],final_source_tokens={'cl100k_base':50})])
        summary = run.summarize(report)['treatments']['surface']
        self.assertEqual(summary['provider_tokens_per_accepted_task'],300)
        self.assertEqual(summary['requests'],2)
        self.assertEqual(summary['first_submission_success'],0)
        attempt['usage'] = dict(complete=False)
        summary = run.summarize(report)['treatments']['surface']
        self.assertFalse(summary['usage_complete'])
        self.assertIsNone(summary['provider_tokens_per_accepted_task'])

    def test_retained_observations_and_costs_reject_corruption(self):
        saved = {name:sys.modules.pop(name,None) for name in ('oracles','retain')}
        original_path = sys.path[:]
        try:
            sys.path.insert(0,str(HERE))
            spec = importlib.util.spec_from_file_location('pilot_validation',HERE/'validate.py')
            validator = importlib.util.module_from_spec(spec); spec.loader.exec_module(validator)
            path = HERE.parents[2]/'docs/spec/results/surface-agent-pilot-first.json'
            original = json.loads(path.read_text())
            data = validator.validate(original)
            def missing_case(d): d['cohort']['tasks'][0]['attempts'][0]['grade']['observations']['clang-san'].pop()
            def wrong_cost(d): d['cohort']['summary']['treatments']['surface']['known_provider_tokens'] -= 1
            def sanitizer(d): next(c for c in d['cohort']['tasks'][0]['attempts'][0]['grade']['commands'] if c['label']=='clang-san')['stderr']='runtime error'
            for mutate in (missing_case,wrong_cost,sanitizer):
                changed = copy.deepcopy(data); mutate(changed)
                with self.subTest(mutation=mutate.__name__),self.assertRaises(AssertionError):
                    validator.validate(dict(records=changed,pool={}))
            repair_path = path.with_name('surface-agent-repairs.json')
            repaired = validator.validate(json.loads(repair_path.read_text()))
            repaired['cohort']['tasks'][0]['attempts'][0]['prompt'] = 'seed and actual feedback omitted'
            with self.assertRaises(AssertionError):
                validator.validate(dict(records=repaired,pool={}))
        finally:
            sys.path[:] = original_path
            for name,value in saved.items():
                sys.modules.pop(name,None)
                if value is not None: sys.modules[name]=value

    def test_optimized_cli_rejects_a_boolean_provider_count(self):
        path = HERE.parents[2]/'docs/spec/results/surface-agent-pilot-first.json'
        expand = runpy.run_path(str(HERE/'retain.py'))['expand']
        data = expand(json.loads(path.read_text()))
        attempt = data['cohort']['tasks'][0]['attempts'][0]
        for usage in (attempt['provider']['usage'], attempt['usage']['raw']):
            self.assertEqual(usage['cache_read_input_tokens'], 0)
            usage['cache_read_input_tokens'] = False
        with tempfile.TemporaryDirectory() as directory:
            changed = Path(directory)/'bad-count.json'
            changed.write_text(json.dumps(dict(records=data, pool={})))
            for receipt, code in [(path, 0), (changed, 1)]:
                with self.subTest(receipt=receipt.name):
                    result = subprocess.run([sys.executable, '-O', str(HERE/'validate.py'), str(receipt)],
                                            capture_output=True, text=True)
                    self.assertEqual(result.returncode, code, result.stderr)
                    self.assertEqual(': validated' in result.stdout, code == 0)


if __name__ == '__main__':
    unittest.main()
