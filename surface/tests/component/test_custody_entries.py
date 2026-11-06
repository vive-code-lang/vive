"""Internal Source-only facts against the preimplementation custody-site oracle.

No Core query, provider operation, Reference program or native product runs.
"""
from copy import copy
from dataclasses import replace
import unittest
from unittest.mock import Mock, patch

from surface.compiler.authored_sites import AuthoredIndexError
from surface.compiler.custody_facts import CustodyUnavailable, collect_entry
from surface.compiler.model import Diagnostic, Token, Type
from surface.compiler.ownership import check_ownership
from surface.compiler.profiles import SourceProfile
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
        def fail_late(program, *, entry_observer):
            def observed(fn, node, *state):
                entry_observer(fn, node, *state)
                if fn.name == 'relay':
                    raise Diagnostic('S_RESOURCE', 'controlled late custody failure', node.token)
            check_ownership(program, entry_observer=observed)
        # Inject a failure after the selected run entry without changing the
        # checked model before the freshness guard. No partial result may escape.
        with patch('surface.compiler.custody_facts.check_ownership', side_effect=fail_late):
            with self.assertRaises(Diagnostic) as error:
                collect_entry(checked, index, site)
        self.assertEqual(error.exception.code, 'S_RESOURCE')

    def test_post_index_model_changes_cannot_erase_or_relabel_a_duty(self):
        def erase_formals(checked):
            checked.functions['relay'].bindings.clear()
        def replace_owner_type(checked):
            checked.functions['relay'].bindings[0].type = Type('Code')
        def replace_parameter_type(checked):
            checked.functions['relay'].parameter_types[0] = Type('Code')
        def change_finalizer(checked):
            checked.resources['Reader'] = Token('read_reader', 7, 1)
        def change_domain(checked):
            checked.domains['Code'] = (0, 1)
        def change_read_mode(checked):
            checked.externals['read_reader'] = replace(checked.externals['read_reader'], mode='take')
        def change_profile(checked):
            checked.source_profile = SourceProfile.CONTROL
        def change_count_profile(checked):
            checked.count_resource_profile = False
        for mutate in (erase_formals, replace_owner_type, replace_parameter_type,
                       change_finalizer, change_domain, change_read_mode,
                       change_profile, change_count_profile):
            with self.subTest(mutate=mutate.__name__):
                checked = self.checked(); index = self.index(checked)
                site = self.select(index, 'relay-return'); mutate(checked)
                with self.assertRaises(AuthoredIndexError) as error:
                    collect_entry(checked, index, site)
                self.assertEqual(error.exception.reason, 'stale-model')

    def test_parameter_container_reordering_is_not_normal_custody_admission(self):
        checked = self.checked()
        checked.functions['run'].bindings.reverse()
        index = self.index(checked)
        with self.assertRaises(CustodyUnavailable) as error:
            collect_entry(checked, index, self.select(index, 'open-ok'))
        self.assertEqual(error.exception.reason, 'normal-parameter-layout-required')

    def test_mutation_during_collection_is_rejected_by_the_final_guard(self):
        checked = self.checked(); index = self.index(checked); site = self.select(index, 'open-ok')
        def change_after_walk(program, *, entry_observer):
            check_ownership(program, entry_observer=entry_observer)
            program.domains['Code'] = (0, 1)
        with patch('surface.compiler.custody_facts.check_ownership', side_effect=change_after_walk):
            with self.assertRaises(AuthoredIndexError) as error:
                collect_entry(checked, index, site)
        self.assertEqual(error.exception.reason, 'stale-model')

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
        with self.assertRaises(AuthoredIndexError) as error:
            index = self.index(checked, source)
            selection = case['select']
            index.select(selection['function_ordinal'], selection['function_name_span'],
                         selection['statement'], selection['head_span'])
        self.assertEqual(error.exception.reason, 'ambiguous-origin')

    def test_collection_preserves_api_and_repeated_observations(self):
        checked = self.checked(); before = checked.api(); index = self.index(checked)
        site = self.select(index, 'open-ok'); first = collect_entry(checked, index, site)
        self.assertEqual(checked.api(), before)
        self.assertEqual(collect_entry(checked, index, site), first)
        self.assertEqual(set(first['domains']), {'Total','Code'})


if __name__ == '__main__':
    unittest.main()
