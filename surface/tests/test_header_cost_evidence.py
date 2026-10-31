"""Cost evidence cannot lose a treatment, guard, command or unfavorable sample."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.evidence')
measurement=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.measurement')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/borrowed-byte-calls/header-costs.json'


class HeaderCostEvidence(unittest.TestCase):
    def test_complete_matched_qualification_and_all_raw_cost_samples(self):
        data=json.loads(REPORT.read_text());evidence.validate(data)
        raw=evidence.expand(data)
        self.assertEqual(evidence.expand(evidence.archive(raw)),raw)

    def test_omitted_guards_samples_costs_and_unsupported_claims_refuse(self):
        raw=evidence.expand(json.loads(REPORT.read_text()))
        for defect in ('command','treatment','runtime','guard','checksum','normal','application','tokens',
                'rss','sanitizer','export','sections','compiler'):
            data=deepcopy(raw);commands={r['label']:r for r in data['commands']}
            if defect=='command':data['commands'].pop()
            elif defect=='treatment':data['artifacts'].pop()
            elif defect=='runtime':data['runtime'].pop()
            elif defect=='guard':commands['core-O2-guards']['stdout']='5 domain/publication controls\n'
            elif defect=='checksum':data['runtime'][0]['checksum']+=1
            elif defect=='normal':data['normal_admission']=True
            elif defect=='application':data['application_comparison']=True
            elif defect=='tokens':data['tokens']['cl100k_base']['with_provider_ratio']=0.4
            elif defect=='rss':data['commands'][0]['max_rss_kib']=-1
            elif defect=='sanitizer':commands['core-sanitized-guard-build']['argv'].remove('-fno-sanitize-recover=all')
            elif defect=='export':commands['core-export']['argv']+=['--trust-foreign-module','anything']
            elif defect=='sections':data['artifacts'][0]['sections']['object']['text']-=1
            else:data['compiler_runs'][0]['elapsed_seconds']/=2
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)

    def test_child_failure_and_timeout_remain_visible(self):
        with tempfile.TemporaryDirectory() as path:
            directory=Path(path)
            result,out,err=measurement.measured([sys.executable,'-c','import sys;print("failed");sys.exit(7)'],
                directory/'failure',cwd=directory)
            self.assertEqual((result['exit_code'],out,err),(7,'failed\n',''))
            self.assertGreater(result['max_rss_kib'],0)
            result,_,_=measurement.measured([sys.executable,'-c','import time;time.sleep(10)'],
                directory/'timeout',cwd=directory,timeout=.02)
            self.assertEqual(result['outcome'],'timeout')
            self.assertNotEqual(result['exit_code'],0)


if __name__=='__main__':unittest.main()
