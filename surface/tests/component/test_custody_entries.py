"""Internal Source-only facts against the preimplementation custody-site oracle.

No Core query, provider operation, Reference program or native product runs.
"""
from copy import copy
import unittest
from unittest.mock import Mock

from surface.compiler.authored_sites import AuthoredIndexError
from surface.compiler.custody_facts import CustodyUnavailable, collect_entry
from surface.compiler.model import Diagnostic, Node, Token
from surface.compiler.ownership import check_ownership
from surface.tests.component.custody_support import ORACLE, SOURCE, SourceFixture


class CustodyEntries(SourceFixture):
    def test_eleven_independent_statement_entry_states(self):
        checked = self.checked(); index = self.index(checked)
        for case in ORACLE['accepted']:
            with self.subTest(case=case['id']):
                facts = collect_entry(checked, index, self.select(index, case['select']))
                self.assertEqual(facts['status'], 'collected-internal')
                self.assertEqual(facts['core_admission'], 'not-run')
                self.assertNotIn('custody_basis', facts)
                self.assertEqual(len(facts['live']), len(case['live']))
                for actual, label in zip(facts['live'], case['live']):
                    self.assert_binding(actual, label)
                required = case.get('function_return_requires', [])
                self.assertEqual(len(facts['function_return_requires']), len(required))
                for actual, label in zip(facts['function_return_requires'], required):
                    self.assert_binding(actual, label)
                if case['loop'] is None:
                    self.assertIsNone(facts['loop'])
                else:
                    loop = ORACLE['loops'][case['loop']]
                    self.assertEqual(facts['loop']['site']['function'], self.function_ref(loop['function']))
                    self.assertEqual(facts['loop']['site']['ordinal'], loop['statement'])
                    self.assertEqual(facts['loop']['site']['head_span'], loop['head_span'])
                    self.assertEqual(facts['loop']['kind'], loop['kind'])
                    self.assertEqual(len(facts['loop']['entry_requires']), len(loop['entry_requires']))
                    for actual, label in zip(facts['loop']['entry_requires'], loop['entry_requires']):
                        self.assert_binding(actual, label)
                for name, label in case.get('name_resolution', {}).items():
                    self.assert_binding(facts['name_resolution'][name], label)
                if 'trap_duty' in case:
                    self.assertEqual(len(facts['trap_duty']), len(case['trap_duty']))
                    for actual, expected in zip(facts['trap_duty'], case['trap_duty']):
                        self.assert_binding(actual['owner'], expected['owner'])
                        self.assertEqual(actual['action'], expected['action'])
                        if 'authority' in expected:
                            self.assertEqual(actual['authority'], expected['authority'])
                if case['id'] == 'A04':
                    self.assertEqual(len(facts['bindings']), 2)
                    self.assertNotEqual(facts['live'][0], facts['name_resolution']['h'])

    def test_exact_selection_does_not_fall_back_to_names_or_nearest_span(self):
        checked = self.checked(); index = self.index(checked)
        with self.assertRaises((AuthoredIndexError, TypeError, ValueError)):
            index.select(3, [11,5,11,8], 7, [22,10,22,18])
        with self.assertRaises((AuthoredIndexError, TypeError, ValueError)):
            index.select(3, [11,5,11,8], 6, [22,11,22,19])

    def test_source_mismatch_and_non_normal_preparation_cannot_certify_facts(self):
        checked = self.checked()
        with self.assertRaises(AuthoredIndexError):
            self.index(checked, SOURCE+'\n')
        index = self.index(checked); site = self.select(index, 'open-ok')
        prepared = copy(checked); prepared._ownership_validated = False
        with self.assertRaises(CustodyUnavailable):
            collect_entry(prepared, index, site)
        called = Mock()
        with self.assertRaises(ValueError):
            check_ownership(prepared, entry_observer=called)
        called.assert_not_called()

    def test_prospective_failure_observer_is_forbidden(self):
        checked = self.checked(); observed = Mock(); prospective = Mock(return_value=True)
        with self.assertRaises(ValueError):
            check_ownership(checked, failure_site=prospective, entry_observer=observed)
        observed.assert_not_called(); prospective.assert_not_called()

    def test_binding_and_walk_budgets_never_truncate_to_empty_valid_facts(self):
        checked = self.checked(); index = self.index(checked)
        for name, options in [('open-ok', dict(max_bindings=0)),
                              ('shadow-continue', dict(max_bindings=1)),
                              ('open-err', dict(max_walk_entries=0))]:
            with self.subTest(name=name, options=options), self.assertRaises(CustodyUnavailable) as error:
                collect_entry(checked, index, self.select(index, name), **options)
            self.assertEqual(error.exception.reason, 'unavailable-budget')
        facts = collect_entry(checked, index, self.select(index, 'shadow-continue'), max_bindings=2)
        self.assertEqual(len(facts['bindings']), 2)
        for value in (True, -1, 33):
            with self.assertRaises(ValueError):
                collect_entry(checked, index, self.select(index, 'open-ok'), max_bindings=value)

    def test_later_custody_failure_discards_already_observed_selected_state(self):
        checked = self.checked(); index = self.index(checked); site = self.select(index, 'open-ok')
        helper = checked.functions['relay']; h = helper.bindings[0]
        # Fault injection into a previously checked AST. The early selected run
        # entry is observed before the later helper fails its retained duty.
        call = Node('call', Token('close_reader', 52, 3), value='close_reader',
                    children=[Node('name', h.token, value='h', binding=h)])
        helper.body[0].children[0].children.append(call)
        with self.assertRaises(Diagnostic) as error:
            collect_entry(checked, index, site)
        self.assertEqual(error.exception.code, 'S_RESOURCE')

    def test_three_semantic_refusals_are_checked_before_collection(self):
        for name in ('R01','R02','R03'):
            case = next(row for row in ORACLE['refused'] if row['id'] == name)
            lines = list(ORACLE['fixtures']['client.vive']); mutation = case['mutate']
            if 'insert_before_line' in mutation:
                lines.insert(mutation['insert_before_line']-1, mutation['text'])
            elif 'replace_line' in mutation:
                lines[mutation['replace_line']-1] = mutation['text']
            else:
                old, new = mutation['all_source_occurrences']; lines = [line.replace(old,new) for line in lines]
            with self.subTest(case=name), self.assertRaises(Diagnostic) as error:
                self.checked('\n'.join(lines)+'\n', retained=name=='R02')
            self.assertEqual(error.exception.code, case['expected_code'])

    def test_marked_return_has_no_first_generated_event_fallback(self):
        case = ORACLE['ambiguous_origin'][0]
        source = '\n'.join([*ORACLE['fixtures']['client.vive'][:10], *case['tail_lines']])+'\n'
        checked = self.checked(source)
        self.assertTrue(checked._ownership_validated)
        with self.assertRaises(AuthoredIndexError):
            index = self.index(checked, source)
            selection = case['select']
            index.select(selection['function_ordinal'], selection['function_name_span'],
                         selection['statement'], selection['head_span'])

    def test_collection_preserves_api_and_repeated_observations(self):
        checked = self.checked(); before = checked.api(); index = self.index(checked)
        site = self.select(index, 'open-ok'); first = collect_entry(checked, index, site)
        self.assertEqual(checked.api(), before)
        self.assertEqual(collect_entry(checked, index, site), first)
        self.assertEqual(set(first['domains']), {'Total','Code'})


if __name__ == '__main__':
    unittest.main()
