"""Raw ABI fields, event order and refusal codes qualify the manual baseline."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence = importlib.import_module('surface.tests.resources.stored-choice.lossless.evidence')
ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / 'docs/research/results/stored-choice-lossless-native.json'


class LosslessResourceNative(unittest.TestCase):
    def test_nine_actual_runs_and_complete_event_histories(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_zero_error_success_trap_and_cleanup_precedence_in_raw_abi(self):
        data = json.loads(REPORT.read_text())
        corpus = json.loads((evidence.HERE / 'cases.json').read_text())
        positions = {c['id']: i for i, c in enumerate(corpus['cases'])}
        raw = {c['label']: c for c in data['commands']}
        for run in data['runs']:
            lines = raw[run['receipt']]['stdout'].splitlines()
            for name, prefix in (
                    ('zero-primary-error', ['1', '1', '0']),
                    ('zero-value-is-success', ['1', '0', '0']),
                    ('trap-remains-trap-after-cleanup-refusals', ['0', str(2**64-1), str(2**64-1)]),
                    ('both-finalizers-refuse-last-wins', ['1', '1', '3'])):
                with self.subTest(strategy=run['strategy'], mode=run['mode'], case=name):
                    self.assertEqual(lines[positions[name]].split()[:3], prefix)

    def test_merged_outcomes_wrong_error_codes_missing_events_and_timeout_fail(self):
        for defect in ('merged', 'code', 'events', 'timeout', 'admission'):
            data = deepcopy(json.loads(REPORT.read_text()))
            receipt = next(c for c in data['commands'] if c['label'] == 'inline-O0-run')
            lines = receipt['stdout'].splitlines()
            if defect == 'merged':
                fields = lines[8].split(); fields[1] = '0'; lines[8] = ' '.join(fields)
            elif defect == 'code':
                fields = lines[4].split(); fields[2] = '1'; lines[4] = ' '.join(fields)
            elif defect == 'events':
                lines[0] = lines[0].replace('release:2:11:ok,', '')
            elif defect == 'timeout':
                receipt['outcome'] = 'timeout'
            else:
                data['new_syntax_admission'] = True
            receipt['stdout'] = '\n'.join(lines) + '\n'
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
