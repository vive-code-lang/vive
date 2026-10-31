"""A batch result must retain all old contracts and every selected execution."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.batch.evidence')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/borrowed-byte-calls/export-batch-qualification.json'


class ByteExportBatchEvidence(unittest.TestCase):
    def test_all_thirty_original_clients_and_actual_native_headers_qualify(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_missing_fields_contracts_refusals_and_execution_are_not_success(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','member','guard','native','normal','old-runtime','api','export','refusal'):
            data=deepcopy(raw);commands={r['label']:r for r in data['commands']}
            if defect=='command':data['commands'].pop()
            elif defect=='member':data['subjects'].pop()
            elif defect=='guard':commands['ordinary-inline-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            elif defect=='native':commands['ordinary-inline-O2']['stdout']='4381 1573 2808\n'
            elif defect=='normal':data['normal_admission']=True
            elif defect=='old-runtime':data['previous_runtime_reexecuted']=True
            elif defect=='api':
                row=commands['ordinary-inline-group'];value=json.loads(row['stdout'])
                value['entries'][0]['api']['functions']['header']['access']['input']='edit';row['stdout']=json.dumps(value)
            elif defect=='export':commands['ordinary-inline-header-export']['argv'][-1]='other'
            else:commands['unknown-last']['exit_code']=0
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
