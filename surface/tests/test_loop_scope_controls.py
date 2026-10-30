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

    def test_internal_expansion_receipts_are_complete_and_lossless(self):
        for name in ('internal-scope', 'internal-malformed'):
            data = json.loads((ROOT / 'docs/research/results/module-failure-loops' / (name + '.json')).read_text())
            with self.subTest(name=name):
                evidence.validate(data)
                self.assertEqual(evidence.archive(evidence.expand(data)), data)

    def test_internal_receipts_cannot_hide_source_or_bypass_the_default_gate(self):
        original = json.loads((ROOT / 'docs/research/results/module-failure-loops/internal-scope.json').read_text())
        for mutation in ('source', 'public', 'recheck', 'map', 'declarations', 'run', 'sanitizer', 'closed'):
            data = evidence.expand(original)
            if mutation == 'source':
                data['surface'][0]['source'] = 'hidden source'
            elif mutation in ('public', 'recheck'):
                data['surface'][0]['report'][{'public': 'public_admission', 'recheck': 'ordinary_custody_rechecked'}[mutation]] = mutation == 'public'
            elif mutation == 'map':
                data['surface'][0]['mappings'] = []
            elif mutation == 'declarations':
                data['commands'].remove(next(c for c in data['commands'] if c['label'].endswith('-declarations')))
            elif mutation == 'run':
                data['runs'].pop()
            elif mutation == 'sanitizer':
                next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            else:
                data['commands'][2]['exit_code'] = 0
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_type_correct_wrong_break_is_detected_despite_identical_custody(self):
        data = json.loads((ROOT / 'docs/research/results/module-failure-loops/wrong-break.json').read_text())
        evidence.validate(data)
        self.assertEqual(evidence.archive(evidence.expand(data)), data)
        changed = evidence.expand(data)
        changed['controls'][0]['intended']['value'] = 5
        with self.assertRaises(AssertionError):
            evidence.validate(changed)

    def test_core_reconciliation_preserves_every_prior_admission_and_snapshot(self):
        for filename in ('core-reconciliation.json', 'foreign-reconciliation.json'):
            data = json.loads((ROOT / 'docs/research/results/module-failure-loops' / filename).read_text())
            evidence.validate_reconciliation(data)
            for mutation in ('missing-query', 'wrong-snapshot', 'count'):
                changed = deepcopy(data)
                if mutation == 'missing-query':
                    changed['commands'].remove(next(c for c in changed['commands'] if 'stdout_receipt' in c))
                elif mutation == 'wrong-snapshot':
                    changed['stdout_pool'][0] = '{}'
                else:
                    changed['exact_c'] -= 1
                with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                    evidence.validate_reconciliation(changed)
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
