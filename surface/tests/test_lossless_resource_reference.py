"""Independent scripted histories retain outcomes and ordered custody events."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence = importlib.import_module('surface.tests.resources.stored-choice.lossless.reference_evidence')
runner = importlib.import_module('surface.tests.resources.stored-choice.lossless.reference_check')
ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / 'docs/research/results/stored-choice-lossless-reference.json'


class LosslessResourceReference(unittest.TestCase):
    def test_actual_reference_and_native_have_equal_common_observations(self):
        evidence.validate_native_common(json.loads(REPORT.read_text()), json.loads(
            (ROOT / 'docs/research/results/stored-choice-lossless-native.json').read_text()))

    def test_environment_uses_inputs_without_expected_observations(self):
        for values, expected in (
                ([0, 1, 7, 11, 1, -1, 0, 1], (0, 0, 1, 0)),
                ([0, 1, 7, 11, 1, -1, 0, 2], (0, 1, 0, 0)),
                ([0, 1, 7, 11, 1, 0, 0, 1], (0, 1, 1, 0)),
                ([0, 1, 7, 11, 1, 1, 0, 1], (0, 0, 1, 0)),
                ([0, 1, 7, 11, 1, -1, 2, 1], (2, 1, 1, 0))):
            self.assertEqual(runner.environment({'input': values}), expected)

    def test_missing_events_merged_errors_leaks_wrong_scripts_and_timeouts_fail(self):
        for defect in ('events', 'merged', 'leak', 'script', 'missing', 'timeout', 'foreign'):
            data = deepcopy(json.loads(REPORT.read_text()))
            receipt = next(c for c in data['commands'] if c['label'] == '0-0-0-0-inline-reference')
            lines = receipt['stdout'].splitlines()
            if defect == 'events':
                lines[0] = lines[0].replace('release:2:11:ok,', '')
            elif defect == 'merged':
                # The primary failure in this environment must remain Err(2).
                index = next(i for i, line in enumerate(lines) if 'primary:2' in line)
                fields = lines[index].split(); fields[1] = '0'; lines[index] = ' '.join(fields)
            elif defect == 'leak':
                fields = lines[0].split(); fields[4] = '8'; lines[0] = ' '.join(fields)
            elif defect == 'script':
                data['environments']['0-0-0-0']['first_owner_refuses'] = 1
            elif defect == 'missing':
                data['runs'].pop()
            elif defect == 'timeout':
                receipt['outcome'] = 'timeout'
            else:
                data['foreign_leaves'] = True
            receipt['stdout'] = '\n'.join(lines) + '\n'
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
