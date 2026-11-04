"""Counterexamples and public editing retain independent answers and authority."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence=import_module('surface.tests.libraries.borrowed-bytes.syntax.qualification_evidence')
ROOT=Path(__file__).resolve().parents[3]/'docs/research/results/borrowed-byte-calls/syntax'


def read(name):
    with gzip.open(ROOT/name,'rt') as source:return json.load(source)


class LiteralPositionQualification(unittest.TestCase):
    def test_all_six_mutants_and_zero_word_public_tools(self):
        evidence.validate_mutants(read('position-mutants.json.gz'))
        evidence.validate_tools(read('position-normal-tools.json.gz'))
        evidence.validate_mutants(read('position-asm-mutants.json.gz'))
        evidence.validate_tools(read('position-asm-tools.json.gz'))

    def test_changed_oracles_false_reference_detections_and_missing_admission_refuse(self):
        for defect in ('oracle','trace-only','admission'):
            data=read('position-mutants.json.gz')
            if defect=='oracle':data['subjects'][0]['original_case']['words']=[999]
            elif defect=='trace-only':next(s for s in data['subjects'] if not s['reference_detected'])['reference_detected']=True
            else:next(r for r in data['commands'] if r['label'].endswith('-changed-admit'))['exit_code']=1
            with self.subTest(defect=defect),self.assertRaises(AssertionError):evidence.validate_mutants(data)

    def test_weakened_sanitizers_or_missing_native_order_refuse(self):
        for defect in ('flags','order'):
            data=read('position-mutants.json.gz')
            if defect=='flags':next(r for r in data['commands'] if r['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            else:
                row=next(s for s in data['subjects'] if not s['reference_detected'])
                row['changed_native'][0]['observed']['trace']=row['original_native'][0]['observed']['trace']
            with self.subTest(defect=defect),self.assertRaises(AssertionError):evidence.validate_mutants(data)

    def test_false_stale_success_missing_bridge_wrong_source_and_fake_word_inputs_refuse(self):
        for defect in ('stale','bridge','source','inputs'):
            data=read('position-normal-tools.json.gz')
            if defect=='stale':next(r for r in data['commands'] if r['label'].endswith('-retarget-stale'))['exit_code']=0
            elif defect=='bridge':data['artifacts'][0]['bridge']=''
            elif defect=='source':data['cases'][0]['files']['source.vive']='module wrong;'
            else:data['artifacts'][0]['reference_input'][0]['inputs']=[0,0,0]
            with self.subTest(defect=defect),self.assertRaises(AssertionError):evidence.validate_tools(data)
