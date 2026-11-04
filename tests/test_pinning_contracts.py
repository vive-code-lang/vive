"""Independent pin/place histories and qualification-failure controls."""
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from value_contracts.pinning.check import qualify
from value_contracts.pinning.model import Places

ROOT = Path(__file__).resolve().parents[1]


class PinningContracts(unittest.TestCase):
    def test_all_literal_states_and_targeted_faults(self):
        report = qualify()
        self.assertEqual(report['checkpoints'], 78)
        self.assertEqual(len(report['controls']), 11)
        self.assertEqual(report['post_model_holdouts']['checkpoints'], 19)
        self.assertEqual(len(report['post_model_holdouts']['controls']), 3)

    def test_faulty_model_crash_is_not_a_semantic_witness(self):
        with patch.object(Places, 'apply', side_effect=RuntimeError('broken model')):
            with self.assertRaisesRegex(RuntimeError, 'broken model'): qualify()

    def test_malformed_fixture_and_unknown_mutation_are_tool_errors(self):
        with self.assertRaises(ValueError): Places(mutation='unknown')
        for instruction in [['typo'], ['pin', 'a'], ['write', 'a', True]]:
            with self.subTest(instruction=instruction), self.assertRaises(ValueError): Places().apply(instruction)

    def test_optimized_checker_requires_exact_observations(self):
        program = '''
import sys
sys.path.insert(0, 'tests')
from value_contracts.pinning import check
from value_contracts.pinning.model import Places
from value_contracts.history_check import QualificationError
original = Places.apply
def erase(self, instruction):
    result = original(self, instruction)
    result['value'] = None
    return result
Places.apply = erase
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
