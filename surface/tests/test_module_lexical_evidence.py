"""Reject a captured helper, lost constructor context or incomplete follow-up."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.modules.lexical.evidence import validate
from surface.tests.modules.evidence import validate as validate_modules
from surface.authoring.modules.reuse.evidence import validate as validate_reuse

ROOT=Path(__file__).resolve().parents[2]


class LexicalEvidence(unittest.TestCase):
    def test_exact_context_and_capture_observations(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-module-lexical.json').read_text())
        validate(evidence)
        for change in ('capture','constructor','clean-root','refusal','trap','stderr','mutation'):
            with self.subTest(change=change):
                edited=copy.deepcopy(evidence);run=edited['runs']['clang']
                if change=='capture':run['native']['entry-shared-next-O2'][1]['observed']['words']=[0,2]
                elif change=='constructor':run['native']['entry-inline-failed-O2'][0]['observed']['words']=[0,2]
                elif change=='clean-root':run['native'].pop('clean-shared-wrapped-sanitized')
                elif change=='refusal':run['rejections'][0]['diagnostic']['code']='S_TYPE'
                elif change=='trap':run['native']['entry-inline-next-O0'][-1]['observed']['words']=[0,0]
                elif change=='stderr':run['sanitizer_execution_stderr_audit']['nonempty']=['diagnostic.stderr']
                else:run['controls'][0]['admitted']=False
                with self.assertRaises(AssertionError):validate(edited)

    def test_prior_module_and_reuse_controls_pass_after_the_fix(self):
        for name,checker,count in [('surface-modules-after-lexical',validate_modules,72),
                                  ('surface-module-reuse-lexical',validate_reuse,576)]:
            evidence=json.loads((ROOT/'docs/spec/results'/f'{name}.json').read_text());checker(evidence)
            for run in evidence['runs'].values():
                audit=run['sanitizer_execution_stderr_audit']
                self.assertEqual(audit['case_run_files'],count)
                self.assertEqual(audit['nonempty'],[])


if __name__=='__main__':unittest.main()
