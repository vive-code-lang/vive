"""Public workflow timing must charge all successful products and extra metadata."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.cost_evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/export-groups/public-costs.json'


class PublicExportCosts(unittest.TestCase):
    def test_every_public_workflow_command_and_raw_sample_is_retained(self):
        evidence.validate(json.loads(REPORT.read_text()))
        evidence.validate(json.loads(REPORT.with_name('public-costs-deferred.json').read_text()))

    def test_missing_samples_artifacts_scope_costs_and_inflated_claims_refuse(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','group','artifact','total','metadata','stdout','tokens','claim'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='group':data['groups'].pop()
            elif defect=='artifact':data['groups'][0]['artifacts'][0]['object_bytes']+=1
            elif defect=='total':data['groups'][0]['command_elapsed_sum']/=2
            elif defect=='metadata':next(r for r in data['groups'] if r['treatment']=='group')['emitted_file_bytes']=0
            elif defect=='stdout':next(r for r in data['commands'] if r['label']=='0-plain-inline-group-emit')['stdout']='{}'
            elif defect=='tokens':data['token_templates']['cl100k_base']['plain-inline-group']=0
            else:data['equal_failure_contract']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
