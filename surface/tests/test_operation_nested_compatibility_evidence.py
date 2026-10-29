"""Native compatibility keeps old policy controls and explicit nested refusal."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.split.evidence import validate

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'
def read(name):return json.loads((RESULTS/name).read_text())


class OperationNestedCompatibilityEvidence(unittest.TestCase):
    def test_old_flat_receiver_survives_the_new_tree_lowering(self):
        validate(read('surface-nested-flat-compatibility.json'),nested_source='flat')

    def test_both_nested_outcomes_keep_all_frozen_observations(self):
        for mode in ('helper','helper-refusal'):
            row=read('surface-nested-'+mode+'-compatibility.json')
            self.assertEqual(set(row['replace_top_level']),{'source_kind','source_maps'})
            base=read(row['base_report']);fields=row['replace_command_fields']
            self.assertEqual(set(fields),{label+suffix for label in ('baseline','wrong-local-value','accept-stale-target','accept-stale-ack')
                                         for suffix in ('-export','-check','-nested-query')})
            for label,change in fields.items():
                self.assertEqual(set(change),{'stdout_bytes'} if label.endswith('-export') else {'stdout'})
            run={**base,**row['replace_top_level'],'commands':[{**c,**fields.get(c['label'],{})} for c in base['commands']]}
            with self.subTest(mode=mode):validate(run,nested_source=mode)
            bad=deepcopy(run)
            bad['derived_contracts']['baseline']['bound_literals']={}
            with self.assertRaises(AssertionError):validate(bad,nested_source=mode)
            bad=deepcopy(run)
            bad['observations']['baseline-clang_O2'][0]['observed']['releases']=0
            with self.assertRaises(AssertionError):validate(bad,nested_source=mode)


if __name__=='__main__':unittest.main()
