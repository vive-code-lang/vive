"""Check the retained real mutation receipt without rerunning language tools."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.host-ordering.source_mutation_evidence')
ROOT = Path(__file__).resolve().parents[3]


class RetainedHostMutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = ROOT / 'docs/research/results/host-source-mutations'
        cls.receipt = json.loads(gzip.decompress((directory / 'mutations.json.gz').read_bytes()))
        cls.summary = json.loads((directory / 'summary.json').read_text())

    def test_complete_real_receipt_and_summary_agree(self):
        result = evidence.validate_report(self.receipt)
        self.assertEqual(result, self.summary['validated'])
        self.assertEqual(self.receipt['coverage'], self.summary['coverage'])
        self.assertEqual(len(self.receipt['git_commands']), 218)
        self.assertEqual(self.receipt['source_revision'], self.summary['source_revision'])
        self.assertEqual(self.receipt['core_tools_built_from'], self.summary['core_tools_built_from'])
        self.assertEqual(self.receipt['recovered_allocated_bytes'], 37003264)
        self.assertEqual(self.summary['remaining_owned_binaries'], 0)

    def test_wrong_results_and_unchanged_siblings_remain_distinct(self):
        observations = self.receipt['observations']
        changed = [row for row in observations if row['role'] == 'changed-witness']
        siblings = [row for row in observations if row['role'] == 'unchanged-success-sibling']
        self.assertEqual((len(changed), len(siblings)), (10, 4))
        for row in changed + siblings:
            actual = {key: row['actual'][key] for key in ('ok', 'words')}
            self.assertEqual(actual != row['original'], row['role'] == 'changed-witness')
            self.assertEqual(row['actual'], row['expected'])

    def test_abi_and_nominal_controls_have_no_runtime_artifacts(self):
        counts = {'abi': 0, 'nominal': 0}
        for row in self.receipt['mutants']:
            if row['category'] not in counts:
                continue
            counts[row['category']] += 1
            self.assertFalse({'rust', 'observer', 'reference', 'reference_inputs'} & row.keys())
            actors = [actor['label'].removeprefix(row['id'] + '-')
                      for actor in self.receipt['commands'] if actor['label'].startswith(row['id'] + '-')]
            self.assertEqual(actors, ['admit', 'snapshot'] if row['category'] == 'abi' else ['refuse'])
        self.assertEqual(counts, {'abi': 4, 'nominal': 2})

    def test_missing_actor_or_relabelled_outcome_cannot_qualify(self):
        for kind in ('missing', 'outcome', 'cleanup'):
            altered = deepcopy(self.receipt)
            if kind == 'missing':
                altered['commands'].pop()
            elif kind == 'outcome':
                altered['observations'][0]['actual']['words'] = [1, 99]
            else:
                altered['cleanup'][0]['removed'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_report(altered)


if __name__ == '__main__':
    unittest.main()
