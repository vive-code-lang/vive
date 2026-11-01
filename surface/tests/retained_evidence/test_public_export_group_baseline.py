"""The new tool must not redefine the preexisting public scalar/module oracle."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/export-groups/single-baseline.json'


class PublicExportGroupBaseline(unittest.TestCase):
    def test_literal_scalar_bool_result_traps_and_changed_module_bodies_qualify(self):
        evidence.validate_baseline(json.loads(REPORT.read_text()))

    def test_oracles_guards_shared_calls_and_execution_cannot_be_omitted(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','case','body','reference','native','guard','admit','profile','claim'):
            data=deepcopy(raw);commands={r['label']:r for r in data['commands']}
            if defect=='command':data['commands'].pop()
            elif defect=='case':data['subjects'][0]['cases'].pop()
            elif defect=='body':commands['private-dependency-inline-square-O2-7']['stdout']='{"ok":true,"words":[49]}'
            elif defect=='reference':commands['plain-inline-classify-reference']['stdout']='{"ok":true,"words":[0,0]}\n'
            elif defect=='native':commands['plain-inline-doubled-O2-51']['stdout']='{"ok":true,"words":[102]}'
            elif defect=='guard':commands['plain-inline-doubled-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            elif defect=='admit':commands['plain-shared-square-admit']['exit_code']=2
            elif defect=='profile':data['subjects'][0]['api']['profile']='different'
            else:data['normal_group_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_baseline(data)


if __name__=='__main__':unittest.main()
