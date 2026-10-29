"""Legacy return membership is not a silent positional-value migration."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.nested.source.ordering.evidence import validate

ROOT=Path(__file__).resolve().parents[2]


class OperationReturnCompatibility(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=json.loads((ROOT/'docs/spec/results/surface-legacy-return-order.json').read_text())

    def test_actual_public_and_native_ordering(self):validate(self.report)

    def test_reordered_values_and_changed_failure_outputs_reject(self):
        for mutation in ('permutation','failure-writes','no-cli','no-wrong-control'):
            report=deepcopy(self.report)
            if mutation=='no-cli':report['commands']=[c for c in report['commands'] if c['label']!='baseline-surface']
            elif mutation=='no-wrong-control':
                report['commands']=[c for c in report['commands'] if not c['label'].startswith('wrong-values-')]
            else:
                label='permuted-clang_O2' if mutation=='permutation' else 'refused-clang_O2'
                value=report['observations'][label]
                value['words']=[2,1] if mutation=='permutation' else [0,0]
                next(c for c in report['commands'] if c['label']==label)['stdout']=json.dumps(value)+'\n'
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,KeyError)):
                validate(report)


if __name__=='__main__':unittest.main()
