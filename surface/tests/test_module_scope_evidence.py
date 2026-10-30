"""Refuse incomplete module-scope histories, hidden bodies and weak sanitizers."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[2]
evidence=importlib.import_module('surface.tests.resources.failure-scope.modules.evidence')


class ModuleScopeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads((ROOT/'docs/research/results/module-failure-scopes/qualification.json').read_text())

    def test_lossless_record_preserves_every_independent_history(self):
        evidence.validate(self.data)
        self.assertEqual(evidence.archive(evidence.expand(self.data)),self.data)

    def test_missing_work_hidden_source_and_weakened_checks_refuse(self):
        for mutation in ('run','case','event','sanitizer','public','source','unchecked','count'):
            data=evidence.expand(self.data)
            if mutation=='run':data['runs'].pop()
            elif mutation=='case':data['runs'][0]['cases'].pop()
            elif mutation=='event':data['runs'][0]['observations'][0]['events']=[]
            elif mutation=='sanitizer':
                row=next(r for r in data['commands'] if r['label'].endswith('-sanitized-build'))
                row['argv'].remove('-fno-sanitize-recover=all')
            elif mutation=='public':data['public_admission']=True
            elif mutation=='source':data['surface'][0]['source_files'].pop('mirror.vive')
            elif mutation=='unchecked':data['surface'][0]['report']['ordinary_custody_rechecked']=False
            else:data['native_observations']-=1
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,IndexError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
