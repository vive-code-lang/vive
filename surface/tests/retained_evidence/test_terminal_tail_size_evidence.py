"""Text reductions stay distinct from whole-ELF and default-admission claims."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.resources.failure-scope.loops.terminal-sharing.size_evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/module-failure-loops/terminal-sharing/size.json'


class TerminalTailSizeEvidence(unittest.TestCase):
    def test_all_eight_matched_rows_keep_fresh_runtime_and_size_receipts(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_missing_rows_wrong_text_sizes_and_admission_claims_refuse(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('row','command','text','export','gate','admission','tokens'):
            data=deepcopy(raw)
            if defect=='row':data['native'].pop()
            elif defect=='command':data['commands'].pop()
            elif defect=='text':data['native'][0]['shared']['text_bytes']-=1
            elif defect=='export':data['native'][0]['shared']['export_bytes']-=1
            elif defect=='gate':data['size_gate']['no_regression_to_explicit']=False
            elif defect=='admission':data['default_admission']=True
            else:data['whole_agent_gate']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError,StopIteration)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
