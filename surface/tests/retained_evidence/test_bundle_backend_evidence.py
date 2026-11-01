"""Backend timing evidence preserves all samples and the same one-library goal."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.backend_evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/export-groups/backend-costs.json'


class BundleBackendEvidence(unittest.TestCase):
    def test_actual_public_commands_pair_identical_products_and_complete_libraries(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_missing_samples_changed_workflow_sizes_or_optimistic_claims_refuse(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('sample','command','manifest','library','guard','ratio','gate','order'):
            data=deepcopy(raw)
            if defect=='sample':data['groups'].pop()
            elif defect=='command':data['commands'].pop()
            elif defect=='manifest':data['groups'][0]['emitted_files'].pop()
            elif defect=='library':data['groups'][0]['shared_bytes']-=1
            elif defect=='guard':data['commands'][0]['argv'].remove('--bundle')
            elif defect=='ratio':data['summary']['plain-inline']['median_paired_ratio']=0.1
            elif defect=='gate':data['whole_agent_gate']=True
            else:data['groups'][0],data['groups'][1]=data['groups'][1],data['groups'][0]
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
