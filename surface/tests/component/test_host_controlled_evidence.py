"""Validate the real controlled-provider receipt without language execution."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.host-ordering.algorithm.controlled_evidence')
ROOT = Path(__file__).resolve().parents[3]


class RetainedControlledProviders(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = ROOT / 'docs/research/results/host-source-controlled'
        cls.receipt = json.loads(gzip.decompress((directory / 'runtime.json.gz').read_bytes()))
        cls.summary = json.loads((directory / 'summary.json').read_text())

    def test_real_receipt_matches_summary_and_frozen_contract(self):
        self.assertEqual(e.validate_report(self.receipt, *e.contracts()), self.summary['validated'])
        for key in ('source_revision', 'core_tools_built_from', 'coverage', 'recovered_allocated_bytes'):
            self.assertEqual(self.receipt[key], self.summary[key])
        self.assertEqual((len(self.receipt['commands']), len(self.receipt['git_commands'])), (339, 1398))
        self.assertEqual((len(self.receipt['fixtures']), len(self.receipt['cleanup'])), (14, 56))
        self.assertEqual(self.summary['remaining_owned_binaries'], 0)

    def test_upper_bound_traps_short_circuits_and_ordinary_errors_stay_distinct(self):
        for identity, expected in (
            ('count-upper-bound', dict(ok=True, words=[1, 4294967295])),
            ('count-overflow', dict(ok=False, words=[])),
            ('invalid-bit', dict(ok=False, words=[])),
            ('empty-skips-index-overflow', dict(ok=True, words=[1, 0])),
            ('nested-skips-name-read', dict(ok=True, words=[1, 0])),
            ('name-mismatch-skips-direction', dict(ok=True, words=[1, 0])),
            ('ordinary-error-host_names_equal', dict(ok=True, words=[0, 0])),
        ):
            rows = [row for row in self.receipt['commands'] if row['label'].endswith('-O3-' + identity)]
            self.assertEqual(len(rows), 2)
            for row in rows:
                value = json.loads(row['stdout'])
                self.assertEqual({key: value[key] for key in ('ok', 'words')}, expected)

    def test_wrong_fixture_or_correlated_wrong_native_answer_refuses(self):
        for kind in ('fixture', 'native', 'missing', 'cleanup'):
            data = deepcopy(self.receipt)
            if kind == 'fixture':
                data['fixtures'][0]['text'] += '\n'
            elif kind == 'native':
                row = next(row for row in data['commands'] if row['label'].endswith('-O3-invalid-bit'))
                value = json.loads(row['stdout'])
                value.update(ok=True, words=[1, 0])
                row['stdout'] = json.dumps(value)
            elif kind == 'missing':
                data['commands'].pop()
            else:
                data['cleanup'][0]['removed'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                e.validate_report(data, *e.contracts())


if __name__ == '__main__':
    unittest.main()
