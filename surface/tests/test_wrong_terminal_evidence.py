"""Type-safe wrong breaks are caught by values even with identical cleanup."""
import importlib
import json
from pathlib import Path
import unittest

runtime=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
ROOT=Path(__file__).resolve().parents[2]/'docs/research/results/module-failure-loops/terminal-sharing'


class WrongTerminalEvidence(unittest.TestCase):
    def test_both_admitted_transformations_diverge_from_the_original_oracles(self):
        records=[runtime.expand(json.loads((ROOT/(name+'.json')).read_text())) for name in ('wrong-shadow','wrong-nested')]
        for report in records:runtime.validate(report)
        self.assertEqual(sum(r['reference_observations'] for r in records),8)
        self.assertEqual(sum(r['native_observations'] for r in records),24)
        for report,(wanted,wrong) in zip(records,[(7,5),(0,1)],strict=True):
            self.assertEqual(len(report['controls']),12)
            for control in report['controls']:
                self.assertEqual(control['intended']['value'],wanted);self.assertEqual(control['observed']['value'],wrong)
                self.assertEqual(control['intended']['events'],control['observed']['events'])
                self.assertEqual(control['intended']['finalizations'],1);self.assertEqual(control['observed']['live'],0)

    def test_missing_detection_and_changed_intended_answers_refuse(self):
        for defect in ('control','answer','case','flag'):
            data=runtime.expand(json.loads((ROOT/'wrong-shadow.json').read_text()))
            if defect=='control':data['controls'].pop()
            elif defect=='answer':data['controls'][0]['intended']['value']=5
            elif defect=='case':data['runs'].pop()
            else:next(r for r in data['commands'] if r['label'].endswith('-emit'))['argv'].remove('--share-terminals')
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                runtime.validate(data)


if __name__=='__main__':unittest.main()
