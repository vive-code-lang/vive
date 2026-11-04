"""Exact-resource duties must survive errors,observer release and tool limits."""
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from value_contracts.duties.check import qualify
from value_contracts.duties.model import Duties
from value_contracts.history_check import QualificationError

ROOT = Path(__file__).resolve().parents[1]


class DutyContracts(unittest.TestCase):
    def test_complete_literals_and_all_targeted_faults(self):
        report = qualify()
        self.assertEqual(report['checkpoints'], 56)
        self.assertEqual(len(report['controls']), 14)
        self.assertEqual(report['post_model_holdouts']['checkpoints'], 13)
        self.assertEqual(len(report['post_model_holdouts']['controls']), 4)

    def test_crash_and_bad_fixtures_are_tool_failures(self):
        with patch.object(Duties, 'apply', side_effect=RuntimeError('broken model')):
            with self.assertRaisesRegex(RuntimeError, 'broken model'): qualify()
        for instruction in [['typo'], ['exit', 'success'], ['terminal', 'a', 'A', 'err-retained', False, 'kept']]:
            with self.subTest(instruction=instruction), self.assertRaises(ValueError): Duties().apply(instruction)

    def test_event_order_is_observable(self):
        original = Duties.apply
        def sorted_events(model, instruction):
            result = original(model, instruction)
            model.events.sort(key=str)
            return result
        with patch.object(Duties, 'apply', sorted_events):
            with self.assertRaisesRegex(QualificationError, 'baseline mismatch'): qualify()

    def test_optimized_qualification_rejects_lost_error_zero(self):
        program = '''
import sys
sys.path.insert(0, 'tests')
from value_contracts.duties import check
from value_contracts.duties.model import Duties
from value_contracts.history_check import QualificationError
original = Duties.apply
def erase(self, instruction):
    result = original(self, instruction)
    if result['value'] == {'kind': 'err-retained', 'code': 0}:
        result['value'] = {'kind': 'ok', 'code': None}
    return result
Duties.apply = erase
try:
    check.qualify()
except QualificationError as error:
    print(str(error).split(':', 1)[0])
else:
    raise SystemExit('FALSE PASS')
'''
        result = subprocess.run([sys.executable, '-O', '-c', program], cwd=ROOT,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
        self.assertEqual(result.stdout.strip(), 'baseline mismatch')


if __name__ == '__main__': unittest.main()
