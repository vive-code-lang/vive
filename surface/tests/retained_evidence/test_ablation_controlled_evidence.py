"""Retained actual controlled receipt checks; no compiler or native rerun."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.host-ordering.algorithm.ablation.controlled_evidence')


class RetainedControlledAblation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[3] / 'docs/research/results/host-ordering-ablation'
        cls.main = e.decode(gzip.decompress((root / 'main36.json.gz').read_bytes()).decode())
        cls.controlled = e.decode(gzip.decompress((root / 'controlled.json.gz').read_bytes()).decode())
        cls.frozen = e.contracts()

    def test_actual_receipt_matches_full_prerequisite_and_frozen_observations(self):
        summary = e.validate_report(self.controlled, self.frozen, self.main)
        self.assertEqual((summary['commands'], summary['Reference'], summary['native']), (1797, 158, 316))
        self.assertEqual(self.controlled['recovered_allocated_bytes'], 1181085696)
        self.assertEqual(self.controlled['remaining_outputs'], [])

    def test_missing_main_actor_cannot_inherit_completion(self):
        main = dict(self.main, commands=self.main['commands'][:-1])
        with self.assertRaises(ValueError): e.validate_report(self.controlled, self.frozen, main)

    def test_ordinary_error_cannot_be_relabelled_as_trap(self):
        commands = list(self.controlled['commands'])
        index = next(i for i, row in enumerate(commands)
                     if row['label'] == 'ordinary-error-host_order_count-A3-shared-O3-ordinary-error-host_order_count')
        row = dict(commands[index]); answer = json.loads(row['stdout']); answer.update(ok=False, words=[])
        row['stdout'] = json.dumps(answer); commands[index] = row
        with self.assertRaises(ValueError):
            e.validate_report(dict(self.controlled, commands=commands), self.frozen, self.main)


if __name__ == '__main__': unittest.main()
