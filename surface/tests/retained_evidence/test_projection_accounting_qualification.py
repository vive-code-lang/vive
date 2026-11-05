"""Retained G/E/K raw evidence integrity; no native or tokenizer execution."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.projection-catalog.accounting.qualification')


class RetainedProjectionQualification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[3] / 'docs/research/results/surface-projection-catalog/joint23.json.gz'
        cls.receipt = e.decode(gzip.decompress(path.read_bytes()).decode())
        cls.frozen = e.contracts()

    def test_fresh_joint_receipt_preserves_all_literals_and_cleanup(self):
        self.assertEqual(e.validate_report(self.receipt, self.frozen),
                         dict(commands=585, groups=8, units=40, Reference=115,
                              native=230, builds=80, cost='not-run'))
        self.assertEqual(len(self.receipt['git_commands']), 2398)
        self.assertEqual(self.receipt['recovered_allocated_bytes'], 298651648)
        self.assertEqual(self.receipt['remaining_outputs'], [])

    def test_last_manual_native_answer_cannot_inherit_success(self):
        rows = list(self.receipt['commands'])
        index = next(i for i in range(len(rows) - 1, -1, -1)
                     if '-core-manual-O3-' in rows[i]['label'])
        row = dict(rows[index])
        answer = json.loads(row['stdout'])
        answer['words'] = [0, 7]
        row['stdout'] = json.dumps(answer)
        rows[index] = row
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, commands=rows), self.frozen)

    def test_missing_guard_or_fabricated_manual_source_map_refuses(self):
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, git_commands=self.receipt['git_commands'][:-1]), self.frozen)
        artifacts = list(self.receipt['artifacts'])
        index = next(i for i, item in enumerate(artifacts) if item['role'] == 'hand-authored-core')
        artifacts[index] = dict(artifacts[index], map={})
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, artifacts=artifacts), self.frozen)


if __name__ == '__main__':
    unittest.main()
