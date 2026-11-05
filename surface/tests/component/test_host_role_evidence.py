"""Validate real correct-role cases and separately admitted mutation evidence."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.host-ordering.algorithm.role_evidence')
ROOT = Path(__file__).resolve().parents[3]


class RetainedAccessorRoles(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = ROOT / 'docs/research/results/host-source-roles'
        cls.receipt = json.loads(gzip.decompress((directory / 'runtime.json.gz').read_bytes()))
        cls.summary = json.loads((directory / 'summary.json').read_text())

    def test_complete_real_receipt_keeps_correct_and_mutant_counts_separate(self):
        self.assertEqual(e.validate_report(self.receipt, *e.contracts()), self.summary['validated'])
        for key in ('source_revision', 'core_tools_built_from', 'coverage', 'recovered_allocated_bytes'):
            self.assertEqual(self.receipt[key], self.summary[key])
        self.assertEqual((len(self.receipt['commands']), len(self.receipt['git_commands'])), (107, 469))
        self.assertEqual((len(self.receipt['cleanup']), self.summary['remaining_owned_binaries']), (14, 0))

    def test_each_mutant_is_admitted_and_keeps_the_parent_abi(self):
        artifacts = {row['id']: row for row in self.receipt['artifacts']}
        mutants = [row for row in artifacts.values() if 'mutation' in row]
        self.assertEqual(len(mutants), 10)
        commands = {row['label']: row for row in self.receipt['commands']}
        for row in mutants:
            parent = artifacts[row['mutation']['parent']]
            self.assertEqual(row['snapshot']['interface'], parent['snapshot']['interface'])
            self.assertEqual(commands[row['id'] + '-admit']['returncode'], 0)
            actual = json.loads(commands[row['id'] + '-O3-roles-012-match']['stdout'])
            self.assertEqual((actual['ok'], actual['words']), (True, [1, 0]))

    def test_missing_admission_or_matching_wrong_outputs_cannot_qualify(self):
        for kind in ('admission', 'output', 'abi', 'cleanup'):
            data = deepcopy(self.receipt)
            mutant = next(row for row in data['artifacts'] if 'mutation' in row)
            if kind == 'admission':
                data['commands'] = [row for row in data['commands'] if row['label'] != mutant['id'] + '-admit']
            elif kind == 'output':
                row = next(row for row in data['commands'] if row['label'] == mutant['id'] + '-O3-roles-012-match')
                value = json.loads(row['stdout'])
                value['words'] = [1, 1]
                row['stdout'] = json.dumps(value)
            elif kind == 'abi':
                mutant['snapshot']['interface']['procedures'].pop()
            else:
                data['cleanup'][0]['removed'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                e.validate_report(data, *e.contracts())


if __name__ == '__main__':
    unittest.main()
