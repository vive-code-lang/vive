"""Normal loop promotion retains its actual old gate and editor recovery."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.resources.failure-scope.loops.admission.evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/module-failure-loops/normal-prechange.json'


class NormalLoopPrechange(unittest.TestCase):
    def test_all_refusals_and_recoverable_unchecked_inspections_are_retained(self):
        evidence.validate_closed(json.loads(REPORT.read_text()))

    def test_missing_commands_changed_diagnostics_or_false_editor_authority_refuse(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','source','diagnostic','editor','admission'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='source':data['sources'].pop()
            elif defect=='diagnostic':data['commands'][0]['stderr']='{"diagnostic":{"code":"S_TYPE"}}'
            elif defect=='editor':
                row=next(r for r in data['commands'] if r['label'].endswith('-inspect'))
                value=json.loads(row['stdout']);value['validation']='surface-check-passed';row['stdout']=json.dumps(value)
            else:data['normal_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_closed(data)


if __name__=='__main__':unittest.main()
