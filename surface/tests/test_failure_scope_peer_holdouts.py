"""Locally replayed independent provider holdouts retain their full observations."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.resources.failure-scope.peer-holdouts.evidence')
ROOT=Path(__file__).resolve().parents[2]
REPORT=ROOT/'docs/research/results/failure-scope-peer-holdouts.json'


class FailureScopePeerHoldouts(unittest.TestCase):
    def test_local_receipts_match_every_independent_peer_row(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_outcomes_authorities_missing_runs_and_wrong_sources_fail(self):
        for defect in ('outcome','authority','missing','pin','view'):
            data=deepcopy(json.loads(REPORT.read_text()))
            if defect=='outcome':
                row=next(c for c in data['commands'] if c['label']=='physical host')
                row['stdout']=row['stdout'].replace('18446744073709551615','0',1)
            elif defect=='authority':
                row=next(c for c in data['commands'] if c['label']=='Core export')
                row['argv'][-1]='$RUNS/wrong/provider.vive'
            elif defect=='missing':
                data['commands'].pop()
            elif defect=='pin':
                data['core_tools_built_from']='0'*40
            else:
                data['observed'][0]['stdout']='merged error and trap'
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)
