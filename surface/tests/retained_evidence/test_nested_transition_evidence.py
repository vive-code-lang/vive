"""Retained error zero and selected cleanup cannot disappear behind pass counts."""
import copy
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
from resources.nested.transitions.evidence import validate


class NestedTransitionEvidence(unittest.TestCase):
    def test_exact_ordinary_and_trap_observations_for_both_arm_orders(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-nested-transitions.json').read_text())
        validate(evidence)
        for order in ('original','reversed'):
            for change in ('zero-is-success','lost-outer','wrong-order','published-trap',
                           'duplicate','wrong-arm-order','dirty-source','lost-refusal','fake-control'):
                with self.subTest(order=order,change=change):
                    edited=copy.deepcopy(evidence);run=edited['runs'][order]['gcc']
                    rows={r['id']:r['observed'] for r in run['native']['shared-O2']}
                    if change=='zero-is-success':rows['retained-refusal-zero']['words'][0]=0
                    elif change=='lost-outer':rows['retained-payload-guard']['finalizations'][0]=0
                    elif change=='wrong-order':rows['retained-payload-guard']['events'][-2:]=list(reversed(rows['retained-payload-guard']['events'][-2:]))
                    elif change=='published-trap':rows['transferred-join-trap']['words']=[0,5,0,0]
                    elif change=='duplicate':run['reference'][-1]=copy.deepcopy(run['reference'][0])
                    elif change=='wrong-arm-order':run['arm_order']='unknown'
                    elif change=='dirty-source':run['source_state_start']['tracked_clean']=False
                    elif change=='lost-refusal':run['rejections'].pop()
                    else:run['controls'][0]['reference']['words']=[1,0,0,0]
                    with self.assertRaises(AssertionError):validate(edited)


if __name__=='__main__':unittest.main()
