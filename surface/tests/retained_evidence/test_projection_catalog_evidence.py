"""Retained finite replay integrity; no compiler or native execution."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.projection-catalog.runtime')


class RetainedProjectionCatalog(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[3] / 'docs/research/results/surface-projection-catalog/runtime.json.gz'
        cls.receipt = e.decode(gzip.decompress(path.read_bytes()).decode())
        cls.frozen = e.contracts()

    def test_actual_receipt_preserves_literals_provenance_and_retirement(self):
        result = e.validate_report(self.receipt, self.frozen)
        self.assertEqual(result, dict(commands=373, groups=7, units=28,
                                      Reference=52, native=104, builds=56))
        self.assertEqual(self.receipt['source_revision'], self.receipt['core_tools_built_from'])
        self.assertEqual(self.receipt['recovered_allocated_bytes'], 208994304)
        self.assertEqual(self.receipt['remaining_outputs'], [])

    def test_changed_native_answer_cannot_inherit_success(self):
        rows = list(self.receipt['commands'])
        index = next(i for i in range(len(rows) - 1, -1, -1) if '-O3-' in rows[i]['label'])
        row = dict(rows[index])
        answer = json.loads(row['stdout'])
        answer['words'] = [0, 99]
        row['stdout'] = json.dumps(answer)
        rows[index] = row
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, commands=rows), self.frozen)

    def test_missing_guard_or_late_retirement_refuses(self):
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, git_commands=self.receipt['git_commands'][:-1]), self.frozen)
        cleanup = list(self.receipt['cleanup'])
        cleanup[0] = dict(cleanup[0], completed_commands=999)
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.receipt, cleanup=cleanup), self.frozen)


if __name__ == '__main__':
    unittest.main()
