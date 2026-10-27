"""Reject missing/corrupt resource-forwarding evidence independently of status."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.resource_forwarding_evidence import validate

ROOT=Path(__file__).resolve().parents[2]


class ResourceForwardingEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record=json.loads((ROOT/'docs/spec/results/surface-resource-forwarding.json').read_text())

    def test_complete_literal_evidence(self):
        self.assertEqual(validate(self.record),dict(reference_per_compiler=608,native_per_compiler=1824,
            source_refusals=7,grant_refusals=40,admitted_mutations=4))

    def test_missing_case_changed_payload_or_close_order_rejects(self):
        for mutation in ('missing','payload','order','live-owner'):
            with self.subTest(mutation=mutation):
                record=copy.deepcopy(self.record)
                rows=record['runs']['clang']['native']['alias-run-inline-O2']
                if mutation=='missing':rows.pop()
                elif mutation=='payload':rows[0]['observed']['words'][1]=9
                elif mutation=='order':rows[0]['observed']['events'][-2:]=rows[0]['observed']['events'][-2:][::-1]
                else:rows[0]['observed']['live'][0]=True
                with self.assertRaises(AssertionError):validate(record)

    def test_source_api_grants_and_sanitizer_controls_are_required(self):
        for mutation in ('source','api','grant','sanitizer','wrong-literal'):
            with self.subTest(mutation=mutation):
                record=copy.deepcopy(self.record);run=record['runs']['gcc']
                if mutation=='source':run['source_state_end']['commit']='0'*40
                elif mutation=='api':record['apis']['alias']['functions']['ordinary']['parameters'][0][1]='mirror.Value'
                elif mutation=='grant':run['grants'].pop()
                elif mutation=='sanitizer':
                    next(c for c in run['commands'] if c['label']=='alias-run-inline-sanitized-ordinary-0-distinct')['stderr_bytes']=1
                else:next(c for c in run['controls'] if c['id']=='wrong-bound-inline')['native']['status']='returned'
                with self.assertRaises(AssertionError):validate(record)


if __name__=='__main__':unittest.main()
