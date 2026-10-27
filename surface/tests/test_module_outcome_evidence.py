"""Reject incomplete or semantically changed named-module evidence."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.modules.outcomes.evidence import validate
ROOT=Path(__file__).resolve().parents[2]


class OutcomeEvidence(unittest.TestCase):
    def test_original_qualification_keeps_its_own_scope(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-module-outcomes-initial.json').read_text())
        validate(evidence,initial=True)
        with self.assertRaises((KeyError,AssertionError)):validate(evidence)

    def test_followup_requires_exact_words_origins_and_all_profiles(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-module-outcomes.json').read_text());validate(evidence)
        for corruption in ('payload-order','inactive-word','trap','holdout','origin','mutation','stderr','source'):
            with self.subTest(corruption=corruption):
                changed=copy.deepcopy(evidence);run=changed['runs']['clang']
                if corruption=='payload-order':run['native']['entry-shared-direct-O2'][2]['observed']['words']=[2,1,0]
                elif corruption=='inactive-word':run['native']['entry-inline-direct-O0'][0]['observed']['words']=[3,1,0]
                elif corruption=='trap':run['native']['clean-shared-audit-sanitized'][-1]['observed']['words']=[0,0,0,0]
                elif corruption=='holdout':run['native'].pop('clean-shared-extract-sanitized')
                elif corruption=='origin':run['rejections'][1]['diagnostic']['source']='entry.vive'
                elif corruption=='mutation':run['controls'][0]['admitted']=False
                elif corruption=='stderr':run['sanitizer_execution_stderr_audit']['nonempty']=['diagnostic.stderr']
                else:run['source_state_start']['tracked_clean']=False
                with self.assertRaises(AssertionError):validate(changed)


if __name__=='__main__':unittest.main()
