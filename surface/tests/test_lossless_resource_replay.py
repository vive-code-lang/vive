"""The fresh Core replay preserves both original evidence scopes and pins."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence = importlib.import_module('surface.tests.resources.stored-choice.lossless.replay_evidence')
REPORT = Path(__file__).resolve().parents[2] / 'docs/research/results/stored-choice-lossless-reconciled.json'


class LosslessResourceReplay(unittest.TestCase):
    def test_both_matching_core_runs_reconstruct_all_receipts(self):
        data = json.loads(REPORT.read_text())
        runs = evidence.materialize(data)
        self.assertEqual(len(runs['native']['commands']), 28)
        self.assertEqual(len(runs['reference']['commands']), 81)

    def test_unrelated_overrides_wrong_base_and_missing_profile_fail(self):
        for defect in ('override', 'base', 'profile'):
            data = deepcopy(json.loads(REPORT.read_text()))
            if defect == 'override':
                data['runs']['native']['overrides']['native_observations'] = 0
            elif defect == 'base':
                data['runs']['reference']['original_source_and_tools'] = data['source_and_tools']
            else:
                del data['runs']['reference']
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.materialize(data)
