"""Named bundle controls keep original behaviors and expose wrong entry routing."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.bundle_evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/export-groups/named-bundle-control.json'


class BundleControlEvidence(unittest.TestCase):
    def test_public_named_imports_bulk_c_one_library_and_literal_cases_qualify(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_missing_entries_bad_oracles_privacy_and_undetected_routing_refuse(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','product','case','native','guard','privacy','mutation','claim'):
            data=deepcopy(raw);commands={r['label']:r for r in data['commands']}
            if defect=='command':data['commands'].pop()
            elif defect=='product':data['groups'][0]['products'].pop()
            elif defect=='case':data['groups'][0]['products'][0]['cases'].pop()
            elif defect=='native':commands['plain-inline-square-O2-3']['stdout']='{"ok":true,"words":[6]}'
            elif defect=='guard':commands['plain-inline-sanitized-library']['argv'].remove('-fno-sanitize-recover=all')
            elif defect=='privacy':commands['privacy-shared-private']['exit_code']=0
            elif defect=='mutation':data['mutation']['detected']=False
            else:data['normal_bundle_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


class BundleCandidateEvidence(unittest.TestCase):
    def report(self):
        return json.loads(REPORT.with_name('bundle-candidate.json').read_text())

    def test_internal_producer_keeps_named_controls_and_literal_runtime_observations(self):
        evidence.validate_flow(self.report())

    def test_missing_publication_oracles_and_backend_receipts_refuse(self):
        for defect in ('command','entry','revision','module','admission','native','privacy','mutation','core'):
            data=self.report();commands={r['label']:r for r in data['commands']};group=data['groups'][0]
            if defect=='command':data['commands'].pop()
            elif defect=='entry':group['manifest']['entries'][0]['core_entry']='bundle_entry_2'
            elif defect=='revision':group['independent_revision']='wrong-source'
            elif defect=='module':group['reply']['core_module']='0-square.vive'
            elif defect=='admission':group['manifest']['core_admission']='passed'
            elif defect=='native':commands['plain-inline-square-O2-3']['stdout']='{"ok":true,"words":[6]}'
            elif defect=='privacy':commands['privacy-shared-private']['exit_code']=0
            elif defect=='mutation':data['mutation']['detected']=False
            else:data['exact_core']=17
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_flow(data)


class BundleNormalEvidence(unittest.TestCase):
    def reports(self):
        return (json.loads(REPORT.with_name('bundle-normal.json').read_text()),
            json.loads(REPORT.with_name('bundle-normal-refusals.json').read_text()))

    def test_normal_launcher_runtime_and_actual_cli_refusals_qualify(self):
        flow,refusals=self.reports()
        self.assertEqual(flow['mode'],'normal');self.assertTrue(flow['normal_bundle_admission'])
        evidence.validate_flow(flow)
        importlib.import_module('surface.tests.export-groups.evidence').validate_refusals(refusals,bundle=True)

    def test_false_admission_missing_flag_and_refusal_success_are_not_passes(self):
        for defect in ('admission','flag','refusal'):
            flow,refusals=self.reports()
            if defect=='admission':flow['normal_bundle_admission']=False
            elif defect=='flag':flow['commands'][0]['argv'].remove('--bundle')
            else:refusals['commands'][0]['exit_code']=0
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_flow(flow)
                importlib.import_module('surface.tests.export-groups.evidence').validate_refusals(refusals,bundle=True)


if __name__=='__main__':unittest.main()
