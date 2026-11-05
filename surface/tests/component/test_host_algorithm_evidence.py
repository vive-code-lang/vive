"""Validate the retained real first-36 campaign without rerunning compilers."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.host-ordering.algorithm.evidence')
ROOT = Path(__file__).resolve().parents[3]


class RetainedHostAlgorithm(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = ROOT / 'docs/research/results/host-source-algorithm'
        cls.receipt = json.loads(gzip.decompress((directory / 'runtime.json.gz').read_bytes()))
        cls.summary = json.loads((directory / 'summary.json').read_text())

    def test_real_first_cohort_matches_summary_and_frozen_contract(self):
        self.assertEqual(e.validate_report(self.receipt, *e.contracts()), self.summary['validated'])
        for key in ('source_revision', 'core_tools_built_from', 'coverage', 'separate_cohorts', 'recovered_allocated_bytes'):
            self.assertEqual(self.receipt[key], self.summary[key])
        self.assertEqual(len(self.receipt['git_commands']), 699)
        self.assertEqual(len(self.receipt['cleanup']), 4)
        self.assertEqual(self.receipt['recovered_allocated_bytes'], 15204352)

    def test_requested_modes_share_one_generated_rust_implementation(self):
        inline, shared = self.receipt['artifacts']
        self.assertEqual((inline['id'], shared['id']), ('inline', 'shared'))
        self.assertEqual(inline['rust'], shared['rust'])
        self.assertTrue(self.summary['identical_generated_rust_between_requested_styles'])
        self.assertEqual(self.summary['validated']['Source_implementations'], 1)
        self.assertEqual(self.summary['separate_cohorts'],
                         dict(accessor16='unrun', controlled8='unrun', ordinary_errors6='unrun', misuse='unrun'))

    def test_correlated_wrong_reference_answer_or_old_policy_call_fails(self):
        for kind in ('answer', 'policy', 'missing', 'cleanup'):
            data = deepcopy(self.receipt)
            if kind == 'answer':
                artifact = data['artifacts'][0]
                artifact['reference'][0]['words'] = [1, 2]
                row = next(row for row in data['commands'] if row['label'] == 'inline-reference')
                row['stdout'] = json.dumps(artifact['reference'])
            elif kind == 'policy':
                data['artifacts'][0]['core'] += '\n  call ordering_host order index result -> good bad\n'
            elif kind == 'missing':
                data['commands'].pop()
            else:
                data['cleanup'][0]['removed'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                e.validate_report(data, *e.contracts())


if __name__ == '__main__':
    unittest.main()
