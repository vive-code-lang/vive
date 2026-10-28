import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('vector_evidence',ROOT/'surface/tests/collections/vector/evidence.py')
evidence=importlib.util.module_from_spec(spec);spec.loader.exec_module(evidence)


class VectorEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record=json.loads((ROOT/'docs/spec/results/surface-vector.json').read_text())

    def test_independent_value_and_allocation_observations(self):
        evidence.validate(self.record)

    def test_incomplete_or_changed_evidence_refuses(self):
        def lost_case(r):r['runs']['clang']['reference']['inline'].pop()
        def leaked_storage(r):r['runs']['gcc']['native']['shared-O2'][0]['observed']['live_blocks']=1
        def wrong_prefix(r):r['runs']['clang']['controls'][1]['native']['words']=[2,10,4,4]
        def erased_refusal(r):r['runs']['gcc']['refusals'].pop()
        def changed_pin(r):r['runs']['clang']['core_tools_built_from']='unqualified'
        def sanitizer_message(r):
            next(x for x in r['runs']['gcc']['commands'] if x['label']=='shared-sanitized')['stderr_bytes']=1
        for change in (lost_case,leaked_storage,wrong_prefix,erased_refusal,changed_pin,sanitizer_message):
            with self.subTest(change=change.__name__):
                altered=copy.deepcopy(self.record);change(altered)
                with self.assertRaises(AssertionError):evidence.validate(altered)


class VectorCoreEvidenceTests(unittest.TestCase):
    def test_independent_handwritten_controls(self):
        record=json.loads((ROOT/'docs/spec/results/surface-vector-core.json').read_text())
        evidence.validate_core(record)
        for path in ('reference','native'):
            changed=copy.deepcopy(record)
            next(iter(changed['runs']['clang'][path].values())).pop()
            with self.assertRaises(AssertionError):evidence.validate_core(changed)
        record['runs']['gcc']['controls'][0]['native']['words']=[0,2,2,1]
        with self.assertRaises(AssertionError):evidence.validate_core(record)


class VectorReconciledEvidenceTests(unittest.TestCase):
    def test_current_core_replay_is_separate(self):
        record=json.loads((ROOT/'docs/spec/results/surface-vector-reconciled.json').read_text())
        revision='052102420373da3d616964d0aefd00d71b4d4913'
        self.assertEqual(set(record['arms']),{'surface','core'})
        evidence.validate(record['arms']['surface'],source=revision,tools=revision)
        evidence.validate_core(record['arms']['core'],source=revision,tools=revision)
        with self.assertRaises(AssertionError):evidence.validate(record['arms']['surface'])
