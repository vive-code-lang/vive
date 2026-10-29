"""Actual module routing preserves independently specified native behavior."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.split.evidence import validate as split
from surface.tests.operations.settlement.evidence import validate as settlement
from surface.tests.operations.settlement.nested.source.evidence import validate_edits
from surface.tests.operations.settlement.nested.continuations import validate as forced

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'
def read(name):return json.loads((RESULTS/name).read_text())


class OperationNestedModuleEvidence(unittest.TestCase):
    def test_fresh_provider_edits_preserve_refusals_and_require_explicit_repairs(self):
        row=read('surface-nested-module-edits.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','entry_route',
                                                       'contracts','source_form','source_rejections'})
        run={**read(row['base_report']),**row['replace_top_level']}
        validate_edits(run,provider_scoped=True,source_module=True)
        bad=deepcopy(run);bad['source_rejections'].pop()
        with self.assertRaises(AssertionError):validate_edits(bad,provider_scoped=True,source_module=True)

    def test_forced_callee_exits_preserve_each_independent_policy_control(self):
        row=read('surface-nested-module-refusals.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','entry_route','scope'})
        run={**read(row['base_report']),**row['replace_top_level']}
        forced(run,source=True,provider_scoped=True,source_module=True)
        bad=deepcopy(run);bad['counts']['mutant_native']=0
        with self.assertRaises(AssertionError):forced(bad,source=True,provider_scoped=True,source_module=True)

    def test_five_module_profiles_retain_all_observations_and_explicit_route(self):
        report=read('surface-nested-module-runtime.json')
        self.assertEqual(report['status'],'passed')
        self.assertEqual([r['profile'] for r in report['profiles']],['helper','helper-refusal','generation','inferred','ambient-refusal'])
        for row in report['profiles']:
            mode=row['profile'];base=read(row['base_report']);fields=row.get('replace_command_fields',{})
            allowed={'source_revision','core_tools_built_from','source_kind','entry_route'}
            helper=mode in ('helper','helper-refusal')
            allowed|={'source_maps','derived_contracts'} if helper else {'limits'}
            self.assertEqual(set(row['replace_top_level']),allowed)
            self.assertLessEqual(set(fields),{c['label'] for c in base['commands']})
            for label,change in fields.items():
                self.assertTrue(label.endswith(('-export','-check','-nested-query')))
                self.assertEqual(set(change),{'stdout_bytes'} if label.endswith('-export') else {'stdout'})
            run={**base,**row['replace_top_level'],'commands':[{**c,**fields.get(c['label'],{})} for c in base['commands']]}
            self.assertTrue(run['source_revision'].startswith('88b9bc2a'))
            def validate(value):
                if helper:split(value,nested_source=mode,nested_module=True)
                else:settlement(value,planned=True,source='ambient' if mode=='ambient-refusal' else mode,
                    generation=mode=='generation',ambient=mode=='ambient-refusal',ambient_refusal=mode=='ambient-refusal',
                    provider_scoped=True,source_module=True)
            with self.subTest(mode=mode):
                validate(run)
                bad=deepcopy(run);bad['entry_route']='public Surface CLI'
                with self.assertRaises(AssertionError):validate(bad)

    def test_relabeling_internal_results_cannot_supply_public_cli_receipts(self):
        report=read('surface-nested-module-runtime.json')
        row=next(r for r in report['profiles'] if r['profile']=='inferred')
        base=read(row['base_report']);fields=row.get('replace_command_fields',{})
        run={**base,**row['replace_top_level'],'commands':[{**c,**fields.get(c['label'],{})} for c in base['commands']]}
        run.update(entry_route='normal public CLI',source_kind='public module provider-scoped row: inferred')
        with self.assertRaises((AssertionError,KeyError)):
            settlement(run,planned=True,source='inferred',provider_scoped=True,public_source=True)

    def test_forced_exit_public_gate_requires_its_own_cli_receipts(self):
        row=read('surface-nested-module-refusals.json')
        run={**read(row['base_report']),**row['replace_top_level']}
        run=json.loads(json.dumps(run).replace('experimental-source','public-source'))
        run.update(entry_route='normal public CLI',scope='public module provider-scoped forced ordinary exits')
        with self.assertRaises((AssertionError,KeyError)):
            forced(run,source=True,provider_scoped=True,public_source=True)

    def test_literal_exchange_public_gate_requires_check_emission_and_context(self):
        report=read('surface-nested-module-runtime.json')
        row=next(r for r in report['profiles'] if r['profile']=='helper')
        base=read(row['base_report']);fields=row.get('replace_command_fields',{})
        run={**base,**row['replace_top_level'],'commands':[{**c,**fields.get(c['label'],{})} for c in base['commands']]}
        run.update(entry_route='normal public CLI',source_kind='public nested compatibility: helper')
        with self.assertRaises((AssertionError,KeyError)):
            split(run,nested_source='helper',public_source=True)

    def test_public_provider_edits_require_real_cli_repairs_and_refusals(self):
        row=read('surface-nested-module-edits.json')
        run={**read(row['base_report']),**row['replace_top_level']}
        run.update(entry_route='normal public CLI',public_surface_nesting=True)
        with self.assertRaises((AssertionError,KeyError)):
            validate_edits(run,provider_scoped=True,public_source=True)


if __name__=='__main__':unittest.main()
