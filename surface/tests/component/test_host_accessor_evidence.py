"""Check the retained real indexed-accessor campaign without compiler runs."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.host-ordering.algorithm.accessor_evidence')
ROOT = Path(__file__).resolve().parents[3]


class RetainedHostAccessors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = ROOT / 'docs/research/results/host-source-accessors'
        cls.receipt = json.loads(gzip.decompress((directory / 'runtime.json.gz').read_bytes()))
        cls.summary = json.loads((directory / 'summary.json').read_text())

    def test_complete_real_receipt_and_summary_agree(self):
        self.assertEqual(e.validate_report(self.receipt, *e.contracts()), self.summary['validated'])
        for key in ('source_revision', 'core_tools_built_from', 'coverage', 'recovered_allocated_bytes'):
            self.assertEqual(self.receipt[key], self.summary[key])
        self.assertEqual(len(self.receipt['git_commands']), 705)
        self.assertEqual((len(self.receipt['cleanup']), self.summary['remaining_owned_binaries']), (24, 0))

    def test_ordinary_zero_false_error_and_entry_failure_are_distinct(self):
        for suffix, answer in (
            ('O3-count-empty-order', dict(ok=True, words=[1, 0])),
            ('O3-names-after-nul-differ', dict(ok=True, words=[1, 0])),
            ('O3-missing-condition-length', dict(ok=True, words=[0, 0])),
            ('O3-full-word-index', dict(ok=False, words=[])),
        ):
            rows = [row for row in self.receipt['commands'] if row['label'].endswith(suffix)]
            self.assertEqual(len(rows), 2)
            for row in rows:
                actual = json.loads(row['stdout'])
                self.assertEqual({key: actual[key] for key in ('ok', 'words')}, answer)

    def test_correlated_wrong_padding_boundary_or_missing_actor_refuses(self):
        for kind in ('padding', 'boundary', 'missing', 'cleanup'):
            data = deepcopy(self.receipt)
            if kind in ('padding', 'boundary'):
                suffix = 'O3-missing-condition-length' if kind == 'padding' else 'O3-full-word-index'
                row = next(row for row in data['commands'] if row['label'].endswith(suffix))
                value = json.loads(row['stdout'])
                value.update(ok=True, words=[0, 99] if kind == 'padding' else [0, 0])
                row['stdout'] = json.dumps(value)
            elif kind == 'missing':
                data['commands'].pop()
            else:
                data['cleanup'][0]['removed'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                e.validate_report(data, *e.contracts())


if __name__ == '__main__':
    unittest.main()
