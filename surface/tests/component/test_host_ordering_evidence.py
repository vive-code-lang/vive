"""Core host-value observations cannot become Source/native claims."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence=import_module('surface.tests.host-ordering.evidence')
ROOT=Path(__file__).resolve().parents[3]


class HostOrderingEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt=json.loads(gzip.decompress((ROOT/'docs/research/results/host-ordering/core.json.gz').read_bytes()))

    def test_complete_literal_Core_host_receipt(self):
        self.assertEqual(evidence.validate(self.receipt),dict(ordering=36,direct=12,capture=12,source=False,native=False))

    def test_scope_cannot_be_promoted(self):
        for key in ('source_execution','native_execution'):
            data=deepcopy(self.receipt);data[key]=True
            with self.subTest(key=key),self.assertRaises(ValueError):
                evidence.validate(data)

    def test_prerequisites_require_immutable_full_Git_revisions(self):
        for key in ('source_revision','core_tools_built_from'):
            for value in (None,'HEAD','main','0c76589f6','g'*40,42):
                data=deepcopy(self.receipt);data[key]=value
                with self.subTest(key=key,value=value),self.assertRaises(ValueError):
                    evidence.validate(data)
            data=deepcopy(self.receipt);del data[key]
            with self.subTest(key=key,missing=True),self.assertRaises(ValueError):
                evidence.validate(data)

    def test_missing_duplicate_failed_or_unlogged_commands_fail(self):
        for kind in ('missing','duplicate','failed','unlogged'):
            data=deepcopy(self.receipt)
            if kind=='missing': data['commands'].pop()
            elif kind=='duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            elif kind=='failed': data['commands'][0]['returncode']=1
            else: data['commands'][0]['stdout']=None
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                evidence.validate(data)

    def test_error_payload_cannot_be_erased_in_matching_summaries(self):
        data=deepcopy(self.receipt)
        subject=next(s for s in data['subjects'] if s['name']=='capture')
        for key in ('actual','expected'):
            next(r for r in subject[key] if r['id']=='first7-empty-error')['words']=[0,0]
        next(c for c in data['commands'] if c['label']=='capture-reference')['stdout']=json.dumps(subject['actual'])
        with self.assertRaises(ValueError): evidence.validate(data)

    def test_success_zero_cannot_be_reclassified_as_refusal(self):
        data=deepcopy(self.receipt)
        subject=next(s for s in data['subjects'] if s['name']=='provider')
        for key in ('actual','expected'):
            row=next(r for r in subject[key] if r['id']=='first0-false-is-success-zero')
            row.update(ok=False,words=[])
        next(c for c in data['commands'] if c['label']=='provider-reference')['stdout']=json.dumps(subject['actual'])
        with self.assertRaises(ValueError): evidence.validate(data)

    def test_host_kind_cannot_be_erased_into_ordinary_nominal(self):
        data=deepcopy(self.receipt)
        subject=next(s for s in data['subjects'] if s['name']=='ordering')
        root=next(p for p in subject['declarations']['procedures'] if p['name']=='ordering_host')
        root['formals'][0]['ty']['kind']='nominal'
        next(c for c in data['commands'] if c['label']=='ordering-declarations')['stdout']=json.dumps(subject['declarations'])
        with self.assertRaises(ValueError): evidence.validate(data)

    def test_changed_host_input_and_counters_fail(self):
        for kind in ('input','count'):
            data=deepcopy(self.receipt)
            if kind=='input': data['subjects'][0]['inputs'][0]['inputs'][0]['name']='Index'
            else: data['reference_observations']=61
            with self.subTest(kind=kind),self.assertRaises(ValueError): evidence.validate(data)


if __name__=='__main__':
    unittest.main()
