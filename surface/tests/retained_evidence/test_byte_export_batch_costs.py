"""Every group must retain fresh queries, guards, artifacts and full commands."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.batch.cost_evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/borrowed-byte-calls/export-batch-costs.json'


class ByteExportBatchCosts(unittest.TestCase):
    def test_all_alternating_complete_costs_and_referenced_stdout(self):
        data=json.loads(REPORT.read_text());evidence.validate(data)
        expanded=evidence.expand(data)
        self.assertEqual(len(expanded['commands']),864)
        self.assertEqual(len(expanded['groups']),36)

    def test_missing_samples_stale_queries_changed_code_and_fake_totals_refuse(self):
        raw=evidence.expand(json.loads(REPORT.read_text()))
        for defect in ('command','group','query','code','artifact','total','order','peak','claim'):
            data=deepcopy(raw);commands={r['label']:r for r in data['commands']}
            if defect=='command':data['commands'].pop()
            elif defect=='group':data['groups'].pop()
            elif defect=='query':commands['0-ordinary-inline-group-query']['argv'][-1]='stale.json'
            elif defect=='code':commands['0-ordinary-inline-group-header-export']['exact_qualified_c']=False
            elif defect=='artifact':data['groups'][0]['artifacts'][0]['object_bytes']+=1
            elif defect=='total':data['groups'][0]['command_elapsed_sum']/=2
            elif defect=='order':data['groups'].reverse()
            elif defect=='peak':data['groups'][0]['peak_rss_kib']=0
            else:data['whole_agent_gate']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)
        archived=json.loads(REPORT.read_text());archived['receipt_base']='../anything.json'
        with self.assertRaises(AssertionError):evidence.expand(archived)


if __name__=='__main__':unittest.main()
