"""Lazy-local results retain their limits, raw outcomes and mixed timing evidence."""
import importlib
import json
from pathlib import Path
import unittest
ROOT=Path(__file__).resolve().parents[2]
REPORTS=ROOT/'docs/research/results/lazy-scalar-locals'
e=importlib.import_module('surface.tests.temporary-words.evidence')
f=importlib.import_module('surface.tests.resources.failure-scope.evidence')
l=importlib.import_module('surface.tests.temporary-words.lazy-locals.evidence')


def read(name):return json.loads((REPORTS/(name+'.json')).read_text())


class LazyScalarEvidence(unittest.TestCase):
    def test_scalar_and_resource_histories_remain_independent(self):
        for name in ('baseline','helpers','loops','consumed-ok','consumed-err','consumed-both','singletons','alias'):
            with self.subTest(suite=name):e.validate_scalar(read(name))
        for name in ('resources','neighbors'):
            data=read(name);f.validate_lazy(data)
            with self.assertRaises(AssertionError):f.validate_temporary(data)
            with self.assertRaises(AssertionError):f.validate_normal(data)
        e.validate_owners(read('owners'),lazy=True)

    def test_initialization_order_controls_and_all_timing_samples_survive(self):
        l.validate_mutations(read('mutations'));l.validate_timing(read('timing'))

    def test_changed_alias_behavior_and_false_refusal_fail(self):
        for defect in ('alias','refusal','instrumentation'):
            data=read('mutations');rows={r['label']:r for r in data['commands']}
            if defect=='alias':rows['early-output-zero-O2-run']['stdout']=rows['baseline-O2-run']['stdout']
            elif defect=='refusal':rows['missing-first-definition-admit']['exit_code']=0
            else:rows['baseline-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(defect=defect),self.assertRaises(AssertionError):l.validate_mutations(data)

    def test_deleted_or_optimistically_relabelled_timing_fails(self):
        for defect in ('sample','median','route'):
            data=read('timing')
            if defect=='sample':data['runs'].pop()
            elif defect=='median':next(iter(data['summary'].values()))['median_ns']=1
            else:data['arms']['after']['qualification_route']='normal-cli-v1'
            with self.subTest(defect=defect),self.assertRaises(AssertionError):l.validate_timing(data)
