"""Check retained editor qualification and its separate preflight failure."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.host-ordering.source_tools_evidence')
ROOT = Path(__file__).resolve().parents[3]


class RetainedHostTools(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = ROOT / 'docs/research/results/host-source-tools'
        cls.receipt = json.loads(gzip.decompress((directory / 'tools.json.gz').read_bytes()))
        cls.failure = json.loads(gzip.decompress((directory / 'failed-absolute-import.json.gz').read_bytes()))
        cls.summary = json.loads((directory / 'summary.json').read_text())

    def test_complete_real_receipt_and_summary_agree(self):
        self.assertEqual(evidence.validate_report(self.receipt, *evidence.contracts()), self.summary['validated'])
        for key in ('source_revision', 'core_tools_built_from', 'coverage', 'environment', 'recovered_allocated_bytes'):
            self.assertEqual(self.receipt[key], self.summary[key])
        self.assertEqual(len(self.receipt['git_commands']), 851)
        self.assertTrue(self.receipt['artifacts_verified'])
        self.assertEqual(self.summary['remaining_owned_binaries'], 0)

    def test_first_import_failure_has_no_runtime_scope(self):
        self.assertEqual(self.failure['status'], 'failed')
        self.assertEqual((len(self.failure['commands']), len(self.failure['git_commands'])), (4, 45))
        self.assertFalse(self.failure['source_execution'])
        self.assertFalse(self.failure['reference_execution'])
        self.assertFalse(self.failure['native_execution'])
        self.assertEqual(self.failure['coverage']['rust_builds'], 0)
        row = self.failure['commands'][-1]
        self.assertEqual(row['label'], 'direct-error-body-edit-provider-before-admit')
        self.assertEqual(row['returncode'], 1)
        self.assertIn('expected a standard library or a relative .vive import', row['stderr'])
        with self.assertRaises(ValueError):
            evidence.validate_report(self.failure, *evidence.contracts())

    def test_provider_free_inspection_does_not_claim_admission(self):
        actors = {row['label']: row for row in self.receipt['commands']}
        observed = json.loads(actors['provider-free-inspect']['stdout'])
        self.assertEqual(actors['provider-free-inspect']['returncode'], 0)
        self.assertEqual(observed['validation'], 'surface-check-failed')
        self.assertEqual(observed['diagnostic']['code'], 'S_LIBRARY')
        self.assertEqual(observed['core_admission'], 'not-run')

    def test_missing_or_correlated_wrong_behavior_cannot_qualify(self):
        for kind in ('missing', 'native', 'schema', 'cleanup'):
            altered = deepcopy(self.receipt)
            if kind == 'missing':
                altered['commands'].pop()
            elif kind == 'native':
                row = next(row for row in altered['commands'] if '/edited/' in row['label'] and '-O3-' in row['label'] and '-build' not in row['label'])
                value = json.loads(row['stdout'])
                value['words'] = [0, 7]
                row['stdout'] = json.dumps(value)
            elif kind == 'schema':
                row = next(row for row in altered['commands'] if row['label'] == 'nested-public-field-order-after-api')
                value = json.loads(row['stdout'])
                value['hosts'][1]['fields'].reverse()
                row['stdout'] = json.dumps(value)
            else:
                altered['cleanup'][0]['removed'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_report(altered, *evidence.contracts())


if __name__ == '__main__':
    unittest.main()
