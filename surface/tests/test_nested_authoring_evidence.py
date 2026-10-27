"""Token comparisons must retain complete behavior and source provenance."""
import copy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'surface/authoring/resources/nested'))
from evidence import validate, validate_inferred, validate_compact, validate_helper


class NestedAuthoringEvidence(unittest.TestCase):
    def test_comparison_cannot_hide_a_cause_cleanup_or_failed_run(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-nested-authoring.json').read_text())
        validate(evidence)
        for change in ('cause','cleanup','trap','duplicate','grant','mutation','source','old-failure'):
            with self.subTest(change=change):
                edited=copy.deepcopy(evidence)
                run=edited['runs']['core']['gcc']
                if change=='cause':run['native']['O2'][0]['observed']['words'][0]=7
                elif change=='cleanup':run['native']['sanitized'][0]['observed']['finalizations'][0]=2
                elif change=='trap':
                    row=next(r for r in run['native']['O0'] if r['observed']['status']=='trap')
                    row['observed']['words']=[0,0,0,0]
                elif change=='duplicate':run['reference'][-1]=copy.deepcopy(run['reference'][0])
                elif change=='grant':run['grants'].pop()
                elif change=='mutation':run['controls'][0]['admitted']=False
                elif change=='source':run['source_state_start']['commit']='0'*40
                else:edited['initial_incomplete_runs']['clang']['status']='passed'
                with self.assertRaises(AssertionError):validate(edited)

    def test_inference_keeps_both_emitters_and_the_three_causes(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-nested-inferred.json').read_text())
        validate_inferred(evidence)
        edited=copy.deepcopy(evidence)
        edited['runs']['clang']['native']['shared-O2'][0]['observed']['words'][0]=7
        with self.assertRaises(AssertionError):validate_inferred(edited)

    def test_reviewed_core_denominator_retains_exact_events(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-nested-compact-core.json').read_text())
        validate_compact(evidence)
        edited=copy.deepcopy(evidence)
        edited['runs']['gcc']['native']['O2'][0]['observed']['events'][-2:]=[
            'close:outer:ok:0','close:inner:ok:0']
        with self.assertRaises(AssertionError):validate_compact(edited)

    def test_checked_close_control_preserves_ordinary_zero_and_invalid_codes(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-nested-helper-core.json').read_text())
        validate_helper(evidence)
        for change in ('refusal','trap','cleanup','grant','control','source'):
            with self.subTest(change=change):
                edited=copy.deepcopy(evidence);run=edited['runs']['gcc']
                if change=='refusal':
                    row=next(r for r in run['native']['O2'] if r['observed']['words'][0]==1)
                    row['observed']['words'][0]=0
                elif change=='trap':
                    row=next(r for r in run['native']['sanitized'] if r['observed']['status']=='trap')
                    row['observed']['words']=[0,0,0,0]
                elif change=='cleanup':run['native']['O0'][0]['observed']['finalizations']=[0,0]
                elif change=='grant':run['grants'].pop()
                elif change=='control':run['controls'][0]['admitted']=False
                else:run['source_state_start']['tracked_clean']=False
                with self.assertRaises(AssertionError):validate_helper(edited)


if __name__=='__main__':unittest.main()
