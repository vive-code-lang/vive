"""The candidate's actual context and provider-mask observations remain explicit."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.resources.failure-scope.loader_evidence')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/failure-scope-loader.json'


class FailureScopeLoaderEvidence(unittest.TestCase):
    def test_real_loader_context_source_and_provider_snapshots_pass(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_false_context_missing_admission_and_stale_provider_masks_fail(self):
        for defect in ('context','source','missing','mask','public'):
            data=deepcopy(json.loads(REPORT.read_text()))
            if defect in ('context','source'):
                row=next(c for c in data['commands'] if c['label']=='scalar-shadow-keep-loader')
                value=json.loads(row['stdout'])
                if defect=='context':value['contexts']['structured']['revision']='wrong-source'
                else:value['contexts']['source']['files']['client.vive']='expanded nodes'
                row['stdout']=json.dumps(value)
            elif defect=='missing':data['commands'].pop()
            elif defect=='mask':
                row=next(c for c in data['commands'] if c['label']=='snapshot-retaining-declarations')
                value=json.loads(row['stdout'])
                next(p for p in value['procedures'] if p['name']=='close_choice')['formals'][0]['err']=False
                row['stdout']=json.dumps(value)
            else:data['public_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)
