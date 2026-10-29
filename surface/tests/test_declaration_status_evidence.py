"""Actual query/CLI receipts preserve checked-source versus I/O classification."""
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / 'surface/tests/interfaces/rejection-status'


class DeclarationStatusEvidence(unittest.TestCase):
    def test_actual_query_cli_context_and_output_preservation_receipts(self):
        data = json.loads((ROOT / 'docs/research/results/declaration-status.json').read_text())
        corpus = json.loads((HERE / 'cases.json').read_text())
        self.assertEqual(data['status'], 'passed')
        self.assertEqual(data['working_changes'], [])
        self.assertEqual(data['source_revision'], data['core_tools_built_from'])
        self.assertRegex(data['source_revision'], r'^[0-9a-f]{40}$')
        self.assertEqual(data['limits'], corpus['limits'])
        self.assertTrue(data['previous_artifacts_preserved'])
        self.assertFalse(data['native_execution'])
        receipts = {c['label']: c for c in data['commands']}
        self.assertEqual(len(receipts), 31)
        self.assertEqual(len(data['commands']), 31)
        for case in corpus['cases']:
            for engine in corpus['engines']:
                prefix = case['id'] + '-' + engine
                raw, wrapped = (receipts[prefix + '-' + label] for label in ('core', 'surface'))
                self.assertEqual((raw['exit_code'], wrapped['exit_code']), (case['core_exit'], case['surface_exit']))
                if case['core_exit'] == 0:
                    self.assertEqual(json.loads(raw['stdout']), json.loads(wrapped['stdout']))
                else:
                    self.assertEqual(raw['stdout'], '')
                    self.assertEqual(wrapped['stdout'], '')
                    result = json.loads(wrapped['stderr'])
                    self.assertEqual(result['status'], case['surface_status'])
                    if case['core_exit'] == 65:
                        self.assertEqual(result['diagnostic']['code'], 'S_CORE_REJECTED')
                        self.assertIn(raw['stderr'].strip(), result['diagnostic']['message'])
        for engine in corpus['engines']:
            self.assertEqual(receipts['missing-entry-' + engine + '-core']['exit_code'], 1)
            self.assertEqual(receipts['missing-entry-' + engine + '-surface']['exit_code'], 3)
            self.assertEqual(receipts['safe-' + engine + '-surface']['exit_code'], 0)
            raw = receipts['unsafe-' + engine + '-core']
            self.assertEqual(raw['exit_code'], 65)
            for label in ('surface', 'emit'):
                receipt = receipts['unsafe-' + engine + '-' + label]
                self.assertEqual(receipt['exit_code'], 2)
                self.assertEqual(receipt['stdout'], '')
                diagnostic = json.loads(receipt['stderr'])['diagnostic']
                self.assertEqual(diagnostic['source'], '$RUNS/unsafe.vive')
                self.assertEqual(diagnostic['code'], 'S_CORE_REJECTED')
                self.assertIn(raw['stderr'].strip(), diagnostic['message'])
                self.assertNotIn('line', diagnostic)
                self.assertNotIn('column', diagnostic)
        context = receipts['unsafe-context']
        self.assertEqual(context['exit_code'], 2)
        self.assertEqual(json.loads(context['stderr'])['status'], 'rejected')


if __name__ == '__main__':
    unittest.main()
