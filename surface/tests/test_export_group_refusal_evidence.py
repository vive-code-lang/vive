"""No invalid group may become a completed output or overwrite an existing one."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.evidence')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/export-groups/candidate-refusals.json'


class ExportGroupRefusalEvidence(unittest.TestCase):
    def test_all_actual_candidate_command_refusals_preserve_source_and_outputs(self):
        evidence.validate_refusals(json.loads(REPORT.read_text()))
        normal=json.loads(REPORT.with_name('normal-refusals.json').read_text())
        evidence.validate_refusals(normal)
        self.assertTrue(normal['normal_group_admission'])
        evidence.validate_refusals(json.loads(REPORT.with_name('dispatch-refusals.json').read_text()))

    def test_missing_refusals_wrong_codes_or_publication_are_not_success(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','case','code','write','claim'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='case':data['cases'].pop()
            elif defect=='code':next(c for c in data['commands'] if c['label']=='unknown-last')['exit_code']=0
            elif defect=='write':data['cases'][0]['output_absent']=False
            else:data['normal_group_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_refusals(data)


if __name__=='__main__':unittest.main()
