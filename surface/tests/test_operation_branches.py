"""Preimplementation branch cases preserve duties and exact typed exits."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_calls import project
from surface.compiler.operation_literals import specialize
from surface.compiler.operation_branches import BranchPlanError, derive, emit_private

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT/'surface/tests/operations/composition'


class OperationBranches(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((HERE/'plan-cases.json').read_text())
        report = json.loads((ROOT/'docs/spec/results/surface-operation-split-planned.json').read_text())
        query = json.loads(next(c for c in report['commands'] if c['label'] == 'provider-query')['stdout'])
        library = CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive', query)
        positive = cls.corpus['positive']
        cls.selected = specialize(project(library, positive['operation']), positive['literals'])

    def test_complete_private_boundary_and_exact_anchor(self):
        plan = derive(self.selected, self.corpus['positive']['arms'])
        expected = self.corpus['expected_contract']
        for edge in ('entry', 'ok', 'err'):
            self.assertEqual(list(plan.boundary.roles(edge)), expected[edge])
        fields = {f.name: f for f in plan.boundary.formals}
        self.assertEqual(fields['late'].core_type, expected['late_type'])
        self.assertEqual(fields['late'].anchor, expected['late_anchor'])
        self.assertEqual(fields['observed'].core_type, expected['observed_type'])
        self.assertNotIn('data', fields)
        self.assertNotIn('value', fields)

    def test_twenty_frozen_bad_neighbors_reject(self):
        for case in self.corpus['negative']:
            arms = deepcopy(self.corpus['positive']['arms'])
            change = case['mutation']
            if 'remove_arm' in change: del arms[change['remove_arm']]
            elif 'add_arm' in change: arms[change['add_arm']] = change['actions']
            else:
                arm = arms[change['arm']]
                if 'insert_before_return' in change: arm.insert(-1, change['insert_before_return'])
                elif 'replace_return' in change: arm[-1] = {'return':change['replace_return']}
                elif 'prepend' in change: arm.insert(0, change['prepend'])
                elif 'append' in change: arm.append(change['append'])
                elif 'remove_action' in change: del arm[change['remove_action']]
                else:
                    edit = change['replace_action']; arm[edit['index']] = edit['with']
            with self.subTest(case=case['id']), self.assertRaises(ValueError):
                derive(self.selected, arms)

    def test_refusal_arm_cannot_read_a_success_only_word(self):
        arms = deepcopy(self.corpus['positive']['arms'])
        arms['err'] = [{'return':['both','observed']}]
        with self.assertRaises(ValueError): derive(self.selected, arms)

    def test_names_and_budget_cannot_escape_the_generated_unit(self):
        plan = derive(self.selected, self.corpus['positive']['arms'])
        for name in ('export', 'finish\nend', '', None):
            with self.subTest(name=name), self.assertRaises(ValueError): emit_private(plan, name)
        arms = deepcopy(self.corpus['positive']['arms'])
        arms['ok'][0:0] = [{'set':'scratch','value':0}]*257
        with self.assertRaises(ValueError): derive(self.selected, arms)

    def test_return_membership_order_does_not_reorder_positional_words(self):
        corpus = json.loads((HERE/'ordering.json').read_text())
        products = []
        for case in corpus['cases']:
            arms = deepcopy(corpus['positive'])
            arms['ok'][-1] = {'return': case['return']}
            plan = derive(self.selected, arms)
            self.assertEqual([f.name for f in plan.boundary.formals],
                             ['slot', 'both', 'notice', 'first', 'second', 'late'])
            products.append(emit_private(plan, 'finish'))
        self.assertEqual(len(set(products)), 1)

    def test_untouched_backing_and_extra_refusal_word_remain_expressible(self):
        arms = {'ok': [{'return': ['late', 'data']}],
                'err': [{'set': 'hint', 'value': 9}, {'return': ['hint', 'both']}]}
        plan = derive(self.selected, arms)
        self.assertEqual(plan.boundary.roles('ok'), ('slot', 'data', 'late'))
        self.assertEqual(plan.boundary.roles('err'), ('slot', 'both', 'hint'))

    def test_diagnostics_identify_missing_roles_and_action_locations(self):
        arms = deepcopy(self.corpus['positive']['arms'])
        arms['ok'][-1] = {'return': ['observed', 'unknown']}
        with self.assertRaises(BranchPlanError) as error:
            derive(self.selected, arms)
        self.assertEqual((error.exception.edge, error.exception.action_index), ('ok', 3))
        self.assertIn('missing: late', str(error.exception))
        self.assertIn('unavailable: unknown', str(error.exception))

    def test_malformed_names_reject_without_a_python_type_error(self):
        for action in ({'drop': ['late']}, {'exchange': {}, 'index': 0, 'word': 'observed', 'refusal': 'continue'},
                       {'set': 'invalid-name', 'value': 0}, {'set': 'local', 'value': True}):
            arms = deepcopy(self.corpus['positive']['arms'])
            arms['ok'].insert(0, action)
            with self.subTest(action=action), self.assertRaises(BranchPlanError) as error:
                derive(self.selected, arms)
            self.assertEqual((error.exception.edge, error.exception.action_index), ('ok', 0))


if __name__ == '__main__':
    unittest.main()
