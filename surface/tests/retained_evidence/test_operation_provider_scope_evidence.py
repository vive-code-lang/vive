"""Scoped calls retain custody receipts and independent native result order."""
from copy import deepcopy
import unittest

from surface.tests.retained_evidence.test_operation_result_row_evidence import read, replay
from surface.tests.operations.settlement.evidence import validate
from surface.tests.operations.settlement.nested.source.evidence import validate_edits
from surface.tests.operations.settlement.nested.continuations import validate as forced
from surface.tests.operations.settlement.nested.source.ordering.evidence import validate as ordered


class OperationProviderScopeEvidence(unittest.TestCase):
    def test_five_runtime_profiles_keep_original_lifecycle_observations(self):
        rows=read('surface-provider-scope-runtime.json')['profiles']
        self.assertEqual([r['source'] for r in rows],['inferred','explicit','generation','ambient','ambient'])
        for row in rows:
            self.assertEqual(set(row['replace_top_level']),{'source_kind','source_revision','core_tools_built_from','limits'})
            run=replay(row)
            self.assertTrue(run['source_revision'].startswith('e0579020'))
            validate(run,planned=True,source=row['source'],generation=row['source']=='generation',
                     ambient=row['source']=='ambient',ambient_refusal=row.get('ambient_refusal',False),provider_scoped=True)

    def test_provider_edits_retain_actual_bare_call_diagnostics_and_repairs(self):
        row=read('surface-provider-scope-edits.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','contracts','source_form','source_rejections'})
        run=replay(row);validate_edits(run,provider_scoped=True)
        changed=deepcopy(run)
        next(r for r in changed['source_rejections'] if r['stage']=='changed-exit')['diagnostic']['column']=26
        with self.assertRaises(AssertionError):validate_edits(changed,provider_scoped=True)

    def test_forced_exits_keep_each_independent_policy_mutant(self):
        row=read('surface-provider-scope-refusals.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','scope'})
        forced(replay(row),source=True,provider_scoped=True)

    def test_distinct_nested_outcomes_and_refusal_sentinels_stay_ordered(self):
        row=read('surface-provider-scope-branches.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','candidate','scope'})
        run=replay(row);ordered(run,candidate='scoped-branches')
        for label in ('baseline-clang_O2','child-refused-clang_O2','refused-clang_O2'):
            changed=deepcopy(run);changed['observations'][label]['words'].reverse()
            with self.subTest(label=label),self.assertRaises(AssertionError):ordered(changed,candidate='scoped-branches')

    def test_public_ordering_requires_fresh_normal_cli_receipts(self):
        run=replay(read('surface-provider-scope-branches.json'))
        run.update(scope='public CLI provider-scoped result row',entry_route='normal public CLI')
        with self.assertRaises((AssertionError,KeyError)):
            ordered(run,candidate='scoped-branches',public_source=True)


if __name__=='__main__':unittest.main()
