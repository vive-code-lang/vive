"""Named result execution stays tied to independent receipts and scope labels."""
from copy import deepcopy
import json
from pathlib import Path
import unittest
from surface.tests.operations.settlement.evidence import validate
from surface.tests.operations.settlement.nested.source.ordering.evidence import validate as order
from surface.tests.operations.settlement.nested.source.evidence import validate_edits
from surface.tests.operations.settlement.nested.continuations import validate as forced

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'

def read(name):return json.loads((RESULTS/name).read_text())
def replay(row):
    base=read(row['base_report'])
    fields=row.get('replace_command_fields',{})
    assert set(fields)<={c['label'] for c in base['commands'] if c['label'].endswith('-export')}
    assert all(set(value)=={'stdout_bytes'} and value['stdout_bytes']>0 for value in fields.values())
    return {**base,**row['replace_top_level'],'commands':[{**c,**fields.get(c['label'],{})} for c in base['commands']]}

class OperationNamedResultEvidence(unittest.TestCase):
    def test_actual_provider_edits_keep_every_new_duty_and_explicit_repair(self):
        row=read('surface-named-result-edits.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','contracts','source_form'})
        run=replay(row);validate_edits(run,named_results=True)
        changed=deepcopy(run)
        changed['contracts'][0]['outer']['ok'].reverse()
        with self.assertRaises(AssertionError):validate_edits(changed,named_results=True)

    def test_real_forced_exits_retain_negative_policy_controls(self):
        row=read('surface-named-result-refusals.json')
        self.assertEqual(set(row['replace_top_level']),{'source_revision','core_tools_built_from','scope'})
        run=replay(row);forced(run,source=True,named_results=True)
        changed=deepcopy(run)
        changed['commands']=[c for c in run['commands'] if not c['label'].startswith('wrong-close-refusal-result')]
        with self.assertRaises((AssertionError,KeyError)):forced(changed,source=True,named_results=True)

    def test_five_profiles_preserve_independent_native_lifecycle_observations(self):
        record=read('surface-named-result-runtime.json')
        self.assertEqual(record['status'],'passed')
        self.assertEqual([r['source'] for r in record['profiles']],['inferred','explicit','generation','ambient','ambient'])
        for row in record['profiles']:
            self.assertEqual(set(row['replace_top_level']),{'source_kind','source_revision','core_tools_built_from','limits'})
            run=replay(row)
            self.assertEqual(run['source_revision'],'d413fd4f90fbac31fff42df189746e8a5db25dbe')
            validate(run,planned=True,source=row['source'],generation=row['source']=='generation',ambient=row['source']=='ambient',
                     ambient_refusal=row.get('ambient_refusal',False),named_results=True)

    def test_named_and_membership_forms_retain_native_order_and_refusal_sentinels(self):
        named=read('surface-named-result-order.json');order(named,candidate='named')
        membership=read('surface-named-membership-order.json')
        self.assertEqual(membership['replace_top_level'],{'candidate':'membership'})
        order(replay(membership),candidate='membership')

    def test_wrong_scope_result_order_and_refusal_writes_are_rejected(self):
        original=read('surface-named-result-order.json')
        for mutation in ('scope','contract','refusal-writes','permutation'):
            record=deepcopy(original)
            if mutation=='scope':record['scope']='public result admission'
            elif mutation=='contract':record['derived_contracts']['baseline']['ok']=['slot','second','first']
            else:
                key=('refused' if mutation=='refusal-writes' else 'permuted')+'-clang_O2'
                value=record['observations'][key];value['words']=[0,0] if mutation=='refusal-writes' else [2,1]
                next(c for c in record['commands'] if c['label']==key)['stdout']=json.dumps(value)+'\n'
            with self.subTest(mutation=mutation),self.assertRaises(AssertionError):order(record,candidate='named')
