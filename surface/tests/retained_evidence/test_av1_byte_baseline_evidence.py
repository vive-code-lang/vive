"""An original Core header comparison does not imply Surface byte admission."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/borrowed-byte-calls/core-baseline.json'


class AV1ByteBaselineEvidence(unittest.TestCase):
    def test_original_and_literal_reference_native_and_guarded_memory_receipts(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_core_baseline_cannot_hide_faults_missing_cases_or_claim_surface_admission(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('surface','run','command','tape','readonly','output','flags','timeout','query','grant'):
            data=deepcopy(raw)
            commands={c['label']:c for c in data['commands']}
            if defect=='surface':data['surface_admitted']=True
            elif defect=='run':data['runs'].pop()
            elif defect=='command':data['commands'].pop()
            elif defect=='tape':data['tape']['accepted_span_beyond_input']=0
            elif defect=='readonly':
                r=json.loads(commands['original-reference']['stdout']);r['unchanged_memory']-=1
                commands['original-reference']['stdout']=json.dumps(r)
            elif defect=='output':commands['O2-right-offset-header-only']['stdout']='{"ok":true,"words":[1,3,5,1]}'
            elif defect=='flags':commands['sanitized-window-build']['argv'].remove('-fsanitize=address,undefined')
            elif defect=='timeout':commands['original-reference']['outcome']='timeout'
            elif defect=='query':
                row=commands['declarations'];q=json.loads(row['stdout'])
                next(p for p in q['procedures'] if p['name']=='av1_sized_obu_header')['formals'][0]['ty']={'kind':'mutbytes'}
                row['stdout']=json.dumps(q)
            else:commands['export-window']['argv']+=['--trust-foreign-module','anything']
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
