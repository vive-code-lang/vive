"""Incomplete execution or a wrong ordinary result cannot qualify loop cleanup."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence = importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
ROOT = Path(__file__).resolve().parents[2]


class LoopScopeControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT / 'docs/research/results/module-failure-loops/explicit-controls.json').read_text())

    def test_every_frozen_history_has_real_admission_and_execution(self):
        evidence.validate(self.data)

    def test_invalid_errors_trap_even_when_the_policy_would_ignore_them(self):
        data = json.loads((ROOT / 'docs/research/results/module-failure-loops/malformed-controls.json').read_text())
        evidence.validate(data)
        for mutation in ('swallowed-trap', 'double-cleanup'):
            changed = deepcopy(data)
            if mutation == 'swallowed-trap':
                changed['runs'][0]['observed']['ok'] = True
            else:
                next(r for r in changed['runs'] if r['receiver'] == 'native')['observed']['finalizations'] = 2
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                evidence.validate(changed)

    def test_weakened_or_incomplete_control_receipts_refuse(self):
        for mutation in ('run', 'event', 'policy', 'sanitizer', 'emit', 'admission', 'count', 'closed'):
            data = deepcopy(self.data)
            if mutation == 'run':
                data['runs'].pop()
            elif mutation == 'event':
                next(r for r in data['runs'] if r['receiver'] == 'native')['observed']['events'] = []
            elif mutation == 'policy':
                data['controls'][0]['keep']['error'] = 9
            elif mutation == 'sanitizer':
                row = next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))
                row['argv'].remove('-fno-sanitize-recover=all')
            elif mutation in ('emit', 'admission'):
                suffix = '-emit' if mutation == 'emit' else '-check'
                row = next(c for c in data['commands'] if c['label'].endswith(suffix))
                data['commands'].remove(row)
            elif mutation == 'count':
                data['native_observations'] -= 1
            else:
                data['commands'][2]['exit_code'] = 0
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
