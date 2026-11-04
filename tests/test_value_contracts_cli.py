"""Real CLI controls for optimized Python and non-destructive report output."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ReadContractCLI(unittest.TestCase):
    def test_fresh_report_and_existing_report_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'report.json'
            command = [sys.executable, '-O', 'tests/value_contracts/check.py', '--report', str(path)]
            result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            before = path.read_bytes()
            report = json.loads(before)
            self.assertEqual(report['status'], 'passed-model-only')
            self.assertIs(report['corpus_matches_frozen_git'], True)
            self.assertEqual(report['policy_comparisons'], 45)
            self.assertEqual(report['python']['optimize'], 1)
            refused = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn('report already exists', refused.stderr)
            self.assertEqual(path.read_bytes(), before)

    def test_optimized_python_cannot_publish_erased_observations(self):
        program = '''
import sys
sys.path.insert(0, 'tests')
import value_contracts.check as check
original = check.execute
def erase(*args, **kwargs):
    result = original(*args, **kwargs)
    result['observations'] = []
    return result
check.execute = erase
try:
    check.qualify()
except check.QualificationError as error:
    print(str(error).split(':', 1)[0])
else:
    raise SystemExit('FALSE PASS')
'''
        result = subprocess.run([sys.executable, '-O', '-c', program], cwd=ROOT,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
        self.assertEqual(result.stdout.strip(), 'baseline mismatch')


if __name__ == '__main__': unittest.main()
