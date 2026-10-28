import copy
import json
from pathlib import Path
import unittest
from public_outcome_effect_evidence import validate

ROOT=Path(__file__).resolve().parents[2]


class PublicOutcomeEffectEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record=json.loads((ROOT/'docs/spec/results/surface-public-outcome-effects.json').read_text())

    def test_full_physical_effect_contract(self):
        validate(self.record)

    def test_corrupted_evidence_refuses(self):
        def missing_history(r):r['runs']['clang']['native']['run-inline-O2'].pop()
        def hidden_event(r):r['runs']['gcc']['controls'][0]['native']['events']=[]
        def invented_reference_detection(r):r['runs']['clang']['controls'][0]['reference_detected']=True
        def missing_grant(r):r['runs']['gcc']['grants'].pop()
        def changed_source(r):r['runs']['clang']['source_state_start']['commit']='unqualified'
        def lost_repeated_attempt(r):r['runs']['clang']['commands'].pop()
        def sanitizer_diagnostic(r):
            next(row for row in r['runs']['gcc']['commands'] if row['label']=='run-inline-sanitized-late-padding')['stderr_bytes']=1
        for change in (missing_history,hidden_event,invented_reference_detection,missing_grant,changed_source,lost_repeated_attempt,sanitizer_diagnostic):
            with self.subTest(change=change.__name__):
                record=copy.deepcopy(self.record);change(record)
                with self.assertRaises(AssertionError):validate(record)
