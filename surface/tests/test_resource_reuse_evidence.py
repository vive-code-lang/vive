"""Retained data must still falsify bad source, allocation and execution claims."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
PATH = ROOT / 'surface/tests/collections/opaque/accounting/evidence.py'
SPEC = importlib.util.spec_from_file_location('resource_reuse_evidence', PATH)
EVIDENCE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(EVIDENCE)


class ResourceReuseEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = EVIDENCE.expand(json.loads(
            (ROOT / 'docs/spec/results/surface-resource-reuse.json').read_text()))

    def test_actual_observations_and_pins(self):
        EVIDENCE.validate(self.record)
        self.assertEqual(self.record['source_start'], 'e498db48351e5ab01836cc2525f65c3237c565ec')
        self.assertEqual(self.record['core_tools_built_from'], 'fbd418e1')

    def test_wrong_value_or_unreleased_allocation_fails(self):
        for field, value in [('words', [0, 99]), ('live_blocks', 1)]:
            changed = copy.deepcopy(self.record)
            changed['native']['probe-inline-shared-clang_O2'][0][field] = value
            with self.assertRaises(AssertionError): EVIDENCE.validate(changed)

    def test_missing_execution_or_sanitizer_output_fails(self):
        changed = copy.deepcopy(self.record)
        changed['commands'].pop()
        with self.assertRaises(AssertionError): EVIDENCE.validate(changed)
        changed = copy.deepcopy(self.record)
        next(c for c in changed['commands'] if c['label'].endswith('-sanitized'))['stderr'] = 'runtime error'
        with self.assertRaises(AssertionError): EVIDENCE.validate(changed)

    def test_different_products_or_undetected_control_fails(self):
        changed = copy.deepcopy(self.record)
        changed['comparisons'][0]['c_equal'] = False
        with self.assertRaises(AssertionError): EVIDENCE.validate(changed)

    def test_direct_core_and_failed_preflights_remain_distinct(self):
        document = json.loads((ROOT / 'docs/spec/results/surface-resource-reuse-core.json').read_text())
        core = EVIDENCE.expand(document)
        EVIDENCE.validate(core)
        self.assertEqual(core['source_start'], 'c8d216f190220562c26af0b70957938b6e3304e2')
        self.assertEqual(len(document['failed_preflight_attempts']), 2)
        for failed in document['failed_preflight_attempts']:
            self.assertEqual(failed['status'], 'failed')
            self.assertEqual(failed['commands'], [])
            with self.assertRaises(AssertionError): EVIDENCE.validate(failed)
        changed = copy.deepcopy(self.record)
        changed['controls'][0]['detected'] = False
        with self.assertRaises(AssertionError): EVIDENCE.validate(changed)


if __name__ == '__main__':
    unittest.main()
