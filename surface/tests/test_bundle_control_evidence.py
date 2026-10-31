"""Named bundle controls keep original behaviors and expose wrong entry routing."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.bundle_evidence')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/export-groups/named-bundle-control.json'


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


if __name__=='__main__':unittest.main()
