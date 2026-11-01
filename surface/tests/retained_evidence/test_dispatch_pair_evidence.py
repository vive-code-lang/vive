"""An import profile cannot replace actual paired compiler-workflow measurements."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.export-groups.dispatch_evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/export-groups/dispatch-paired.json'


class DispatchPairEvidence(unittest.TestCase):
    def test_all_source_snapshots_full_commands_raw_pairs_and_sizes_are_retained(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_missing_pairs_changed_sources_cpu_code_or_optimistic_summaries_refuse(self):
        raw=json.loads(REPORT.read_text())
        for defect in ('command','pair','changed','cpu','code','size','summary','claim'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='pair':data['groups'].pop()
            elif defect=='changed':data['changed_paths'].append('surface/compiler/frontend.py')
            elif defect=='cpu':data['machine']['pinned_cpu']=-1
            elif defect=='code':next(c for c in data['commands'] if c['label']=='0-plain-inline-after-square-export')['exact_qualified_c']=False
            elif defect=='size':data['groups'][0]['artifacts'][0]['shared_bytes']+=1
            elif defect=='summary':data['summary']['plain-inline']['median_paired_ratio']=0.5
            else:data['whole_agent_gate']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
