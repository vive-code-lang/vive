"""Retain the actual bounded runtime receipt, without rerunning its compilers."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

runner = import_module('surface.tests.host-ordering.run_source_runtime')
ROOT = Path(__file__).resolve().parents[3]
PLAN, BEHAVIOR, PROVIDERS = [json.loads((runner.HERE/name).read_text()) for name in
                            ('source-plan.json', 'behavior.json', 'provider-cases.json')]
REPORT = json.loads(gzip.decompress((ROOT/'docs/research/results/host-source-runtime/runtime.json.gz').read_bytes()))


class HostSourceRuntimeEvidence(unittest.TestCase):
    def test_actual_receipt_has_all_guarded_actors_and_observations(self):
        self.assertEqual(runner.validate_report(REPORT, PLAN, BEHAVIOR, PROVIDERS),
                         dict(source_cases=15, core_units=30, reference_observations=148,
                              exports=30, builds=60, native_observations=296, source=True, native=True))
        self.assertEqual(REPORT['source_revision'], '3ab05992913be7dc629f82ffccf05a1a5c09d48e')
        self.assertEqual(REPORT['recovered_allocated_bytes'], 224002048)
        self.assertEqual(len(REPORT['cleanup']), 60)

    def test_ordinary_zero_errors_and_selected_guard_traps_stay_distinct(self):
        answers = {(row['unit'], row['mode'], row['id']): row['actual'] for row in REPORT['observations']}
        for style in ('inline', 'shared'):
            for mode in ('O0', 'O3'):
                for case, identity, ok, words in (
                    ('first_desc7-guarded', 'first7-empty-error', True, [0, 7]),
                    ('first_desc0-guarded', 'first0-empty-error-zero', True, [0, 0]),
                    ('first_desc0-guarded', 'first0-false-is-success-zero', True, [1, 0]),
                    ('ignore-wide-success', 'success-wide-empty', False, []),
                    ('error_wide-allowed-by-domain', 'error-wide-empty', True, [0, 256]),
                ):
                    actual = answers[(case+'/'+style, mode, identity)]
                    self.assertIs(actual['ok'], ok)
                    self.assertEqual(actual['words'], words)

    def test_missing_actual_actor_or_observation_and_changed_source_guard_refuse(self):
        for field in ('commands', 'subjects', 'observations', 'git_commands', 'cleanup'):
            data = deepcopy(REPORT); data[field].pop()
            with self.subTest(field=field), self.assertRaises(ValueError):
                runner.validate_report(data, PLAN, BEHAVIOR, PROVIDERS)

    def test_matching_corrupted_raw_and_summary_answers_cannot_replace_literals(self):
        data = deepcopy(REPORT)
        row = next(r for r in data['observations'] if r['unit'] == 'first_desc7-guarded/inline'
                   and r['mode'] == 'O0' and r['id'] == 'first7-empty-error')
        row['actual']['words'] = row['expected']['words'] = [0, 0]
        actor = next(c for c in data['commands']
                     if c['label'] == row['unit']+'-'+row['mode']+'-'+row['id'])
        actor['stdout'] = json.dumps(row['actual'])
        with self.assertRaises(ValueError):
            runner.validate_report(data, PLAN, BEHAVIOR, PROVIDERS)


if __name__ == '__main__':
    unittest.main()
