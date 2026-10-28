import importlib.util
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parents[1] / 'authoring/agent-pilot'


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


if __name__ == '__main__':
    unittest.main()
