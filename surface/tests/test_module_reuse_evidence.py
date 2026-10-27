"""All source arms and exact zero-error/trap observations must survive counting."""
import copy
import json
from pathlib import Path
import unittest

from surface.authoring.modules.reuse.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class ModuleReuseEvidence(unittest.TestCase):
    def test_complete_arm_and_native_observations(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-module-reuse.json').read_text())
        validate(evidence)
        for change in ('cause','trap','lane','source','control','duplicate'):
            with self.subTest(change=change):
                altered=copy.deepcopy(evidence);run=altered['runs']['gcc']
                if change=='cause':run['native']['core-flat-direct-8-O2'][0]['observed']['words']=[0,0]
                elif change=='trap':run['native']['surface-modular-shared-1-sanitized'][-1]['observed']['words']=[0,0]
                elif change=='lane':run['native'].pop('surface-flat-inline-1-sanitized')
                elif change=='source':run['source_state_end']['tracked_clean']=False
                elif change=='control':run['controls'][0]['admitted']=False
                else:run['reference']['core-modular-direct-1'][-1]=run['reference']['core-modular-direct-1'][0]
                with self.assertRaises(AssertionError):validate(altered)


if __name__=='__main__':unittest.main()
