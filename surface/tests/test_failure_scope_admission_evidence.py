"""Additional source-neighbor execution cannot substitute for normal admission."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.resources.failure-scope.evidence')
ROOT=Path(__file__).resolve().parents[2]
REPORT=ROOT/'docs/research/results/failure-scope-admission-neighbors.json'


class FailureScopeAdmissionEvidence(unittest.TestCase):
    def test_all_neighbor_bodies_and_independent_controls_execute(self):
        data=json.loads(REPORT.read_text());evidence.validate_admission(data)
        self.assertEqual(len(data['commands']),447)
        self.assertEqual(len(data['runs']),129)

    def test_wrong_policy_cleanup_duplicate_missing_runs_and_public_flags_fail(self):
        for defect in ('policy','cleanup','missing','public','refusal'):
            data=deepcopy(json.loads(REPORT.read_text()))
            if defect in ('policy','cleanup'):
                row=next(c for c in data['commands'] if c['label']=='scalar-shadow-keep-inline-original-O2-run')
                lines=row['stdout'].splitlines()
                i=next(i for i,s in enumerate(lines) if 'primary:2' in s and ':refused' in s)
                fields=lines[i].split()
                if defect=='policy':fields[2]='4'
                else:fields[-1]+=','+fields[-1].split(',')[-1]
                lines[i]=' '.join(fields);row['stdout']='\n'.join(lines)+'\n'
            elif defect=='missing':data['runs'].pop()
            elif defect=='public':data['public_admission']=True
            else:
                row=next(c for c in data['commands'] if c['label']=='third-owner-isolated-check')
                payload=json.loads(row['stdout']);payload['diagnostic']['code']='S_TYPE'
                row['stdout']=json.dumps(payload)
                next(c for c in data['source_checks'] if c['id']=='third-owner')['isolated']=payload
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_admission(data)

    def test_historical_and_neighbor_evidence_formats_are_not_interchangeable(self):
        with self.assertRaises(AssertionError):evidence.validate(json.loads(REPORT.read_text()))
        original=ROOT/'docs/research/results/failure-scope-experiment.json'
        with self.assertRaises(AssertionError):evidence.validate_admission(json.loads(original.read_text()))
