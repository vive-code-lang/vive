"""Candidate integration retains old artifacts, revisions and literal behavior."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.evidence')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/export-groups/candidate.json'


class ExportGroupFlowEvidence(unittest.TestCase):
    def test_candidate_reaches_real_core_reference_and_guarded_native(self):
        evidence.validate_flow(json.loads(REPORT.read_text()))
        normal=json.loads(REPORT.with_name('normal.json').read_text())
        evidence.validate_flow(normal)
        self.assertTrue(normal['normal_group_admission'])
        fresh=json.loads(REPORT.with_name('scalar-call-normal.json').read_text())
        evidence.validate_flow(fresh)
        self.assertEqual(evidence.expand_flow(fresh)['core_tools_built_from'][:8],'85e454af')
        composition=json.loads(REPORT.with_name('composition-normal.json').read_text())
        evidence.validate_flow(composition)
        self.assertEqual(evidence.expand_flow(composition)['core_tools_built_from'][:8],'7d2c2708')
        evidence.validate_flow(json.loads(REPORT.with_name('dispatch-normal.json').read_text()))

    def test_missing_or_changed_artifacts_claims_revisions_and_guards_refuse(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','member','revision','api','c','guard','result','claim'):
            data=deepcopy(raw);commands={r['label']:r for r in data['commands']}
            if defect=='command':data['commands'].pop()
            elif defect=='member':data['subjects'].pop()
            elif defect=='revision':data['groups'][0]['manifest']['revision']='0'*40
            elif defect=='api':data['groups'][0]['manifest']['entries'][0]['api']['profile']='other'
            elif defect=='c':data['subjects'][0]['exact_c']=False
            elif defect=='guard':commands['plain-inline-square-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            elif defect=='result':commands['plain-inline-classify-O2-0']['stdout']='{"ok":true,"words":[0,0]}'
            else:data['normal_group_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_flow(data)


if __name__=='__main__':unittest.main()
