"""Validate retained public-tool observations, without executing those tools."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.projection-catalog.tools')


class RetainedProjectionTools(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[3] / 'docs/research/results/surface-projection-catalog/tools.json.gz'
        cls.receipt = e.decode(gzip.decompress(path.read_bytes()).decode())
        cls.frozen = e.contracts()

    def test_actual_two_histories_keep_their_nonruntime_boundary(self):
        self.assertEqual(e.validate_report(self.receipt, self.frozen),
                         dict(commands=21, histories=2, provider_admissions=4, snapshots=4,
                              stale_refusals=1, whole_graph_refusals=1, Reference=0, native=0, builds=0))
        self.assertEqual(len(self.receipt['git_commands']), 125)
        self.assertEqual(self.receipt['artifacts'], [])

    def test_successful_edit_cannot_inherit_stale_refusal_evidence(self):
        rows = list(self.receipt['commands'])
        index = next(i for i, row in enumerate(rows) if row['label'] == 'stale-apply')
        rows[index] = dict(rows[index], returncode=0, stderr='', stdout=json.dumps({'status': 'applied'}))
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, commands=rows), self.frozen)

    def test_missing_guard_or_source_mode_change_refuses(self):
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, git_commands=self.receipt['git_commands'][:-1]), self.frozen)
        rows = list(self.receipt['commands'])
        row = dict(rows[-1], tree_after=dict(rows[-1]['tree_after']))
        name = 'fixtures/stale/source.vive'
        row['tree_after'][name] = dict(row['tree_after'][name], mode='0644')
        rows[-1] = row
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, commands=rows), self.frozen)


if __name__ == '__main__':
    unittest.main()
