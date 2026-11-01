"""An admitted wrong byte program must actually disagree with the original oracle."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.mutation_evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/borrowed-byte-calls/admitted-mutations.json'


class ByteMutationEvidence(unittest.TestCase):
    def test_correct_and_six_admitted_wrong_translations_execute_independently(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_archive_round_trip_preserves_all_sources_programs_and_process_receipts(self):
        raw=evidence.expand(json.loads(REPORT.read_text()))
        self.assertEqual(len(raw['surface']),12)
        self.assertEqual(len(raw['programs']),36)
        self.assertEqual(len(raw['commands']),734)
        self.assertEqual(len(raw['runs']),480)
        self.assertEqual(evidence.expand(evidence.archive(raw)),raw)

    def test_cannot_claim_detection_with_missing_admission_wrong_oracle_or_weaker_receivers(self):
        raw=evidence.expand(json.loads(REPORT.read_text()))
        for defect in ('run','command','duplicate','admission','observed','detected','core','api','guarded','flags','timeout','normal'):
            data=deepcopy(raw);commands={r['label']:r for r in data['commands']}
            if defect=='run':data['runs'].pop()
            elif defect=='command':data['commands'].pop()
            elif defect=='duplicate':data['programs'].append(deepcopy(data['programs'][0]))
            elif defect=='admission':next(r for r in data['commands'] if r['label'].endswith('-check'))['exit_code']=1
            elif defect=='observed':
                next(r for r in data['runs'] if r['receiver']=='native' and r['wrong'])['observed']=dict(ok=True,words=[1,5,3,1])
            elif defect=='detected':next(r for r in data['runs'] if r['receiver']=='native' and r['wrong'])['detected']=False
            elif defect=='core':data['programs'][0]['mutated_core']=data['programs'][0]['original_core']
            elif defect=='api':data['surface'][0]['api']['functions']['window']['access']['input']='edit'
            elif defect=='guarded':
                next(r for r in data['commands'] if '-right-' in r['label'])['argv'][-1]='left'
            elif defect=='flags':next(r for r in data['commands'] if r['label'].endswith('-sanitized-build'))['argv'].remove('-fsanitize=address,undefined')
            elif defect=='timeout':next(r for r in data['commands'] if r['label'].endswith('-reference'))['outcome']='timeout'
            else:data['normal_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
