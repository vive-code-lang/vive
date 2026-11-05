"""Retained actual receipt integrity, not a compiler/native rerun."""
import gzip
from importlib import import_module
from pathlib import Path
import json
import unittest

e = import_module('surface.tests.host-ordering.algorithm.ablation.main_evidence')


class RetainedAblationMain(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[3] / 'docs/research/results/host-ordering-ablation/main36.json.gz'
        cls.receipt = e.decode(gzip.decompress(path.read_bytes()).decode())
        cls.frozen = e.contracts()

    def test_actual_raw_receipt_matches_frozen_behavior_and_retirement(self):
        summary = e.validate_report(self.receipt, self.frozen)
        self.assertEqual((summary['commands'], summary['Reference'], summary['native']), (979, 432, 864))
        self.assertEqual(self.receipt['remaining_outputs'], [])
        self.assertEqual(self.receipt['recovered_allocated_bytes'], 91230208)

    def test_changed_last_native_answer_cannot_inherit_pass_flag(self):
        data = dict(self.receipt, commands=list(self.receipt['commands']))
        index = next(i for i in range(len(data['commands']) - 1, -1, -1)
                     if data['commands'][i]['label'].startswith('A3-shared-O3-'))
        row = dict(data['commands'][index]); value = json.loads(row['stdout']); value['words'] = [0, 99]
        row['stdout'] = json.dumps(value); data['commands'][index] = row
        with self.assertRaises(ValueError): e.validate_report(data, self.frozen)

    def test_missing_final_guard_or_delayed_retirement_refuses(self):
        data = dict(self.receipt, git_commands=self.receipt['git_commands'][:-1])
        with self.assertRaises(ValueError): e.validate_report(data, self.frozen)
        cleanup = list(self.receipt['cleanup']); cleanup[0] = dict(cleanup[0], completed_commands=999)
        with self.assertRaises(ValueError): e.validate_report(dict(self.receipt, cleanup=cleanup), self.frozen)


if __name__ == '__main__': unittest.main()
