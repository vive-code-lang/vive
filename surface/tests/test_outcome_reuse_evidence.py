"""All source arms and exact zero-error/trap observations must survive counting."""
import copy
import json
from pathlib import Path
import unittest

import importlib.util

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('outcome_reuse_evidence', ROOT/'surface/authoring/modules/outcome-reuse/evidence.py')
module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
validate = module.validate


class OutcomeReuseEvidence(unittest.TestCase):
    def test_complete_arm_and_native_observations(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-outcome-reuse.json').read_text())
        validate(evidence)
        for change in ('cause','trap','lane','source','control','duplicate','stderr'):
            with self.subTest(change=change):
                altered=copy.deepcopy(evidence);run=altered['runs']['gcc']
                if change=='cause':run['native']['core-flat-direct-8-O2'][0]['observed']['words']=[0,0]
                elif change=='trap':run['native']['surface-modular-shared-1-sanitized'][-1]['observed']['words']=[0,0]
                elif change=='lane':run['native'].pop('surface-flat-inline-1-sanitized')
                elif change=='source':run['source_state_end']['tracked_clean']=False
                elif change=='control':run['controls'][0]['admitted']=False
                elif change=='stderr':run['sanitizer_execution_stderr_audit']['nonempty']=['diagnostic']
                else:run['reference']['core-modular-direct-1'][-1]=run['reference']['core-modular-direct-1'][0]
                with self.assertRaises(AssertionError):validate(altered)


if __name__=='__main__':unittest.main()
