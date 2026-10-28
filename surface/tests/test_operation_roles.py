"""Frozen selected-role cases cannot capture the untouched custody complement."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_calls import project
from surface.compiler.operation_literals import specialize
from surface.compiler.operation_branches import derive, emit_private
from surface.compiler.operation_roles import replace_role
from surface.tests.operations.split.evidence import expand_roles

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT/'surface/tests/operations/composition'


class OperationRoles(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((HERE/'role-cases.json').read_text())
        record = json.loads((ROOT/'docs/spec/results/surface-operation-branch-plan.json').read_text())
        query = json.loads(next(c for c in record['commands'] if c['label'] == 'provider-query')['stdout'])
        library = CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive', query)
        cls.selected = specialize(project(library, 'target_first'), {'value': 0})

    def test_retained_role_runtime_is_a_distinct_executed_profile(self):
        results = ROOT/'docs/spec/results'
        base = json.loads((results/'surface-operation-branch-plan.json').read_text())
        record = json.loads((results/'surface-operation-role-plan.json').read_text())
        observed = expand_roles(base, record)
        self.assertIn('selected-role', observed['source_kind'])
        changed = deepcopy(base)
        changed['observations']['baseline-clang_O0'][0]['observed']['releases'] = 0
        with self.assertRaises(AssertionError): expand_roles(changed, record)

    def test_full_contract_and_explicit_branch_control_agree(self):
        plan = replace_role(self.selected, self.corpus['positive'])
        expected = self.corpus['expected_contract']
        for edge in ('entry', 'ok', 'err'):
            self.assertEqual(list(plan.boundary.roles(edge)), expected[edge])
        explicit = json.loads((HERE/'plan-cases.json').read_text())['positive']
        control = derive(self.selected, explicit['arms'])
        self.assertEqual(plan.boundary, control.boundary)
        self.assertEqual(emit_private(plan, 'finish'), emit_private(control, 'finish'))

    def test_twenty_frozen_capture_and_custody_refusals(self):
        for case in self.corpus['negative']:
            value = deepcopy(self.corpus['positive']); actions = value['actions']
            for key, change in case['mutation'].items():
                if key in ('edge', 'role'): value[key] = change
                elif key == 'prepend': actions.insert(0, change)
                elif key == 'append': actions.append(change)
                elif key == 'return': actions[-1] = {'return': change}
                elif key == 'remove_action': del actions[change]
                elif key == 'replace_action': actions[change['index']] = change['with']
                else: self.fail('unhandled frozen mutation')
            with self.subTest(case=case['id']), self.assertRaises(ValueError):
                replace_role(self.selected, value)


if __name__ == '__main__':
    unittest.main()
