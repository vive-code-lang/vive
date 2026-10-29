"""Canonical rows retain independent observations, including distinct branches."""
import json
from pathlib import Path
import unittest
from surface.tests.operations.settlement.evidence import validate
from surface.tests.operations.settlement.nested.source.evidence import validate_edits
from surface.tests.operations.settlement.nested.continuations import validate as forced

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'
def read(name):return json.loads((RESULTS/name).read_text())
def replay(row):
    base=read(row['base_report']);fields=row.get('replace_command_fields',{})
    assert set(fields)<={c['label'] for c in base['commands'] if c['label'].endswith('-export')}
    assert all(set(v)=={'stdout_bytes'} and v['stdout_bytes']>0 for v in fields.values())
    return {**base,**row['replace_top_level'],'commands':[{**c,**fields.get(c['label'],{})} for c in base['commands']]}

class OperationResultRowEvidence(unittest.TestCase):
    def test_five_lifecycle_profiles_preserve_all_original_observations(self):
        report=read('surface-result-row-runtime.json')
        self.assertEqual(report['status'],'passed')
        self.assertEqual([r['source'] for r in report['profiles']],['inferred','explicit','generation','ambient','ambient'])
        for row in report['profiles']:
            self.assertEqual(set(row['replace_top_level']),{'source_kind','source_revision','core_tools_built_from','limits'})
            run=replay(row)
            self.assertEqual(run['source_revision'],'f8d31668eea68d1d556ca87b9c946b7fdbf9fd95')
            validate(run,planned=True,source=row['source'],generation=row['source']=='generation',ambient=row['source']=='ambient',ambient_refusal=row.get('ambient_refusal',False),result_row=True)

    def test_actual_provider_edits_and_repairs_keep_complete_result_contracts(self):
        row=read('surface-result-row-edits.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','contracts','source_form'})
        validate_edits(replay(row),result_row=True)

    def test_real_refusals_preserve_independent_wrong_policy_controls(self):
        row=read('surface-result-row-refusals.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','scope'})
        forced(replay(row),source=True,result_row=True)
